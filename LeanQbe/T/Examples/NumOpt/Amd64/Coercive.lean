/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Proc.Coercive
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 `byteSem` Coercive Sublevel Convergence Corollaries (`<= std3`)

Lifts `CoerciveProc` directly through `Solver.bwenVerifiedSolverX64_spec`,
`Solver.bwenVerifiedSolverX64_arena_spec`, and `Solver.bwenVerifiedSolverReal` onto the linked
x86-64 machine-code `CodeImage` `bwenVerifiedSolverImg` under `byteSem`:
- `bwenVerifiedSolverX64_coercive_{enet,lasso}_convergence` & `_arena` (**zero `hRun`!**)
- `bwenVerifiedSolverX64_coercive_{enet,lasso}_total` (`Realization.exists_returns`, **zero
  `hRun`** — guaranteed halting + coercive convergence!)
- `bwenVerifiedSolverX64_coercive_enet_archimedean_primal_dist`: guaranteed halting +
  `[ArchimedeanField R]` sharp strong-convexity primal distance!
- `bwenVerifiedSolverX64_unbounded_cert_{enet,lasso}` (literal `±∞` on `obs.rc = 1#64`)
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.Coercive

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt.Amd64.Solver
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs

/-- **Closed x86-64 `byteSem` Unconditional Finite-Wide-Box Coercive Elastic Net Convergence
(`obs.rc = 0#64 ∨ 1#64`, `|lo|, |hi| ≤ 2^200`, `<= std3`):**
Lifted directly through `bwenVerifiedSolverX64_spec` onto `bwenVerifiedSolverImg` under `byteSem`.
Automatically discharges `BwenBoxRegime`, `hcurv`, `BoxFeas β*` for ANY unconstrained global
minimizer `β*`, and `H0`, yielding (under `hRun`: `work[48] = P.n ≠ 0`, witnessing 8-byte pointer
alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`) unconstrained global
`tol`-optimality over ALL `γ : RVec P.p` and L2 sublevel membership. (For literal `±∞` wire inputs
on `obs.rc = 1#64`, see `bwenVerifiedSolverX64_unbounded_cert_enet`.) -/
public theorem bwenVerifiedSolverX64_coercive_enet_convergence
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_enet_of_post
    (CodeImage.post_of_returns (bwenVerifiedSolverX64_spec workLen outLen hout) hdom hret)
    hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin htolNN hMaxLt hlo hhi hMX hMy hMsub
    hMbox hMlam hMρ hrhoPos hX hy hlam hrhoLo hrhoHi hSubSq hWideLo hWideHi hBoxBd hEnv hMin
    hFloor hBudget

/-- **Closed x86-64 `byteSem` Unconditional Finite-Wide-Box Coercive Pure LASSO Convergence
(`obs.rc = 0#64 ∨ 1#64`, `|lo|, |hi| ≤ 2^200`, `ρ = 0, λ_min > 0`, `<= std3`):**
Lifted directly through `bwenVerifiedSolverX64_spec` onto `bwenVerifiedSolverImg` under `byteSem`.
Automatically discharges `BwenBoxRegime`, `hcurv`, `0 < D_box2`, `0 < L`, `BoxFeas β*` for ANY
unconstrained global minimizer `β*`, and `0 < H0`, yielding (under `hRun`: `work[48] = P.n ≠ 0`,
witnessing 8-byte pointer alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧
workLen % 8 = 0`) unconstrained global `tol`-optimality over ALL `γ : RVec P.p` AND automatic L1
sublevel-box membership. (For literal `±∞` wire inputs on `obs.rc = 1#64`, see
`bwenVerifiedSolverX64_unbounded_cert_lasso`.) -/
public theorem bwenVerifiedSolverX64_coercive_lasso_convergence
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_lasso_of_post
    (CodeImage.post_of_returns (bwenVerifiedSolverX64_spec workLen outLen hout) hdom hret)
    hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin htolPos hMaxLt hlo hhi hMX hMy hMsubPos
    hMbox hMlam hlamPos hcMinPos hX hy hlamLo hlamHi hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd
    hEnv hMin hEwBudget hFloorBudget hBudget

/-- **Closed x86-64 `byteSem` Literal `±∞` Elastic Net Certified Unconstrained Optimality
(`<= std3`):** -/
public theorem bwenVerifiedSolverX64_unbounded_cert_enet
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {rhoMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hng0 : P.ng = 0)
    (hloInf : ∀ j, P.lo j = none) (hhiInf : ∀ j, P.hi j = none)
    (hrhoPos : 0 < rhoMin) (hrhoLo : ∀ j, rhoMin ≤ P.rho j) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_unbounded_cert_enet_sound
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP haBytes houtFit hng0 hloInf hhiInf hrhoPos hrhoLo

/-- **Closed x86-64 `byteSem` Literal `±∞` Pure LASSO Certified Unconstrained Optimality
(`<= std3`):** -/
public theorem bwenVerifiedSolverX64_unbounded_cert_lasso
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {lamMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hng0 : P.ng = 0)
    (hloInf : ∀ j, P.lo j = none) (hhiInf : ∀ j, P.hi j = none)
    (hlamPos : 0 < lamMin) (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_unbounded_cert_lasso_sound
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP haBytes houtFit hng0 hloInf hhiInf hlamPos hlamLo

/-- **`hRun`-Free Closed x86-64 `byteSem` Coercive Elastic Net Convergence (`<= std3`):** -/
public theorem bwenVerifiedSolverX64_coercive_enet_arena
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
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
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_enet_convergence_arena
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hng0 htolFin htolNN hMaxLt hlo hhi hMX hMy hMsub
    hMbox hMlam hMρ hrhoPos hX hy hlam hrhoLo hrhoHi hSubSq hWideLo hWideHi hBoxBd hEnv hMin
    hFloor hBudget

/-- **`hRun`-Free Closed x86-64 `byteSem` Coercive Pure LASSO Convergence (`<= std3`):** -/
public theorem bwenVerifiedSolverX64_coercive_lasso_arena
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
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
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_lasso_convergence_arena
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hng0 htolFin htolPos hMaxLt hlo hhi hMX hMy hMsubPos
    hMbox hMlam hlamPos hcMinPos hX hy hlamLo hlamHi hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd
    hEnv hMin hEwBudget hFloorBudget hBudget

/-- **Closed x86-64 Total Termination + Coercive Elastic Net Convergence
(`bwenVerifiedSolverX64_coercive_enet_total`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_coercive_enet_total
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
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
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        let tol := f64ValRat (vsolvEffTolBits aws)
        let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
        normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
        (∀ γ : RVec P.p,
          P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨obs, hret, hP, _⟩ := bwenVerifiedSolverX64_total_returns workLen outLen hout hdom
  exact ⟨obs, hret, bwen_vsolv_coercive_enet_convergence_arena hP hi hpBytes hdecP haBytes
    houtFit hWorkFit hng0 htolFin htolNN hMaxLt hlo hhi hMX hMy hMsub hMbox hMlam hMρ hrhoPos
    hX hy hlam hrhoLo hrhoHi hSubSq hWideLo hWideHi hBoxBd hEnv hMin hFloor hBudget⟩

/-- **Closed x86-64 Total Termination + Coercive Pure LASSO Convergence
(`bwenVerifiedSolverX64_coercive_lasso_total`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_coercive_lasso_total
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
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
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        let tol := f64ValRat (vsolvEffTolBits aws)
        let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
        l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
        (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
        (∀ γ : RVec P.p,
          P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨obs, hret, hP, _⟩ := bwenVerifiedSolverX64_total_returns workLen outLen hout hdom
  exact ⟨obs, hret, bwen_vsolv_coercive_lasso_convergence_arena hP hi hpBytes hdecP haBytes
    houtFit hWorkFit hng0 htolFin htolPos hMaxLt hlo hhi hMX hMy hMsubPos hMbox hMlam hlamPos
    hcMinPos hX hy hlamLo hlamHi hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd hEnv hMin
    hEwBudget hFloorBudget hBudget⟩

/-- **Closed x86-64 Total Termination + Coercive Elastic Net → `[ArchimedeanField R]` Sharp
Primal Distance (`rhoMin * ‖βOut - β*‖₂² ≤ 2 * tol`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_coercive_enet_archimedean_primal_dist
    {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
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
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let Reg := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin Reg.L Reg.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        let tol := f64ValRat (vsolvEffTolBits aws)
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        let B := P.toBwenProblem loVal hiVal hlo hhi (hcurv_of_rhoMin P hrhoPos hrhoLo)
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        B.BoxFeasR βR ∧
        ∀ βStarR : Fin P.p → R, B.BoxFeasR βStarR →
          (∀ z : Fin P.p → R, B.BoxFeasR z → B.objR βStarR ≤ B.objR z) →
          ofRat (R := R) rhoMin * normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / rhoMin) := by
  obtain ⟨obs, hret, outBs, betaWs, houts, hbl, hbb, hfin, hbox, _, hgapU⟩ :=
    bwenVerifiedSolverX64_coercive_enet_total workLen outLen hout hdom hi hpBytes hdecP haBytes
      houtFit hWorkFit hng0 htolFin htolNN hMaxLt hlo hhi hMX hMy hMsub hMbox hMlam hMρ hrhoPos
      hX hy hlam hrhoLo hrhoHi hSubSq hWideLo hWideHi hBoxBd hEnv hMin hFloor hBudget
  let B := P.toBwenProblem loVal hiVal hlo hhi (hcurv_of_rhoMin P hrhoPos hrhoLo)
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hbwen := decodeProbWords_ng0_bwen hdecP hng0
  have hrat : ∀ γ : RVec P.p, B.BoxFeas γ →
      B.obj βOut - B.obj γ ≤ f64ValRat (vsolvEffTolBits aws) := fun γ _ => by
    have h1 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi (hcurv_of_rhoMin P hrhoPos hrhoLo)
      (fun g => Or.inl (hbwen g)) βOut (fun _ => 0)
    have h2 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi (hcurv_of_rhoMin P hrhoPos hrhoLo)
      (fun g => Or.inl (hbwen g)) γ (fun _ => 0)
    rw [h1, h2]; exact hgapU γ
  exact ⟨obs, hret, outBs, betaWs, houts, hbl, hbb, hfin, (B.boxFeasR_ofRat_iff βOut).mpr hbox,
    fun βStarR hSR hminR => B.primal_dist_sq_le_of_rat_opt hbox hrat hSR hminR hrhoPos hrhoLo⟩

#assert_std3 bwenVerifiedSolverX64_coercive_enet_convergence
#assert_std3 bwenVerifiedSolverX64_coercive_lasso_convergence
#assert_std3 bwenVerifiedSolverX64_coercive_enet_arena
#assert_std3 bwenVerifiedSolverX64_coercive_lasso_arena
#assert_std3 bwenVerifiedSolverX64_coercive_enet_total
#assert_std3 bwenVerifiedSolverX64_coercive_lasso_total
#assert_std3 bwenVerifiedSolverX64_coercive_enet_archimedean_primal_dist
#assert_std3 bwenVerifiedSolverX64_unbounded_cert_enet
#assert_std3 bwenVerifiedSolverX64_unbounded_cert_lasso

end LeanQbe.T.Examples.NumOpt.Amd64.Coercive
