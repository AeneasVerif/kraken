/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptSolver
public import LeanQbe.T.Examples.NumOpt.Tier2Proc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Tier-2 Block Convergence (`bwenVerifiedSolverImg`)

Reuses the exact linked x86-64 machine-code `CodeImage` `bwenVerifiedSolverImg` and compilation
certificate `bwenVerifiedSolverCert` verbatim (zero re-linking, `0` Arm64 imports, `<= std3`,
`0` `sorry`) to lift **Tier-2 Disjoint-Block Strongly-Convex Convergence** (Group LASSO,
Sparse-Group LASSO, Elitist LASSO, and heterogeneous block mixes, `P.ng > 0`) directly onto
x86-64 `byteSem`:
- `bwenVerifiedSolverTier2Real : Realization byteSem bwenVerifiedSolverTier2Unit`
- `bwenVerifiedSolverX64_tier2_spec`: `bwenVerifiedSolverImg.Spec byteSem` carrying
  `bwenVerifiedSolverTier2Post outLen`.
- **`bwenVerifiedSolverX64_tier2_block_convergence`** (`#assert_std3`, `<= std3`): direct x86-64
  machine-code convergence theorem on `bwenVerifiedSolverImg` under `byteSem`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptTier2Conv

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOpt
open LeanQbe.T.Amd64.Examples.NativeNumOptSolver
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs

/-- Closed host-free x86-64 `byteSem` realization of `bwenVerifiedSolverTier2Unit` (`55` fns,
reusing `bwenVerifiedSolverCert` & `bwenVerifiedSolverImg` verbatim with zero re-linking!). -/
@[expose] public noncomputable def bwenVerifiedSolverTier2Real :
    Realization byteSem bwenVerifiedSolverTier2Unit :=
  realizeLinked_inlinePlan bwenVerifiedSolverTier2Unit numOptInlPlan bwenVerifiedSolverCert
    (by decide) bwenVerifiedSolverImg ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_vsolv_solve_and_check_bytes`,
lifting BOTH certified Fenchel duality AND Tier-2 disjoint-block code-level convergence onto
`bwenVerifiedSolverImg`! -/
public theorem bwenVerifiedSolverX64_tier2_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverTier2Post outLen) :=
  bwenVerifiedSolverTier2Real.lift List.mem_cons_self
    (bwenVerifiedSolverTier2_callSpec workLen outLen hout)

/-- **Closed Host-Free x86-64 Machine-Code Tier-2 Disjoint-Block Convergence
(`bwenVerifiedSolverX64_tier2_block_convergence`, `<= std3`):**
Directly on the linked x86-64 machine-code image `bwenVerifiedSolverImg` under `byteSem`
(`bwenVerifiedSolverImg.Returns byteSem ... ins obs`), for ANY Tier-2 strongly-convex (`ρMin > 0`)
Group LASSO, Sparse-Group LASSO, Elitist LASSO, or heterogeneous block problem (`P.ng > 0`) with
static regime `R` and iteration budget `R.codeIterBound H0 tol ≤ vsolvEffMaxIters aws`, whenever
`hRun` (`work[48] = P.n ≠ 0`, witnessing 8-byte pointer alignment and
`bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`) holds, executing
`bwen_vsolv_solve_and_check_bytes` on `bwenVerifiedSolverImg` delivers a finite box-feasible
`βOut` in `outBs[64..64+8*P.p)` with
`∃ sOut, P.NormBounds βOut sOut ∧ P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ tol`! -/
public theorem bwenVerifiedSolverX64_tier2_block_convergence
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (R : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β)
    (hFloor : R.E_cyc / (1 - R.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : R.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      P.BoxFeas βOut ∧
      ∃ sOut : Fin P.effNg → Rat,
        P.NormBounds βOut sOut ∧
        P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) :=
  tier2_block_convergence_of_post
    (CodeImage.post_of_returns (bwenVerifiedSolverX64_tier2_spec workLen outLen hout) hdom hret)
    hi hpBytes hdecP haBytes houtFit hRun hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar
    hH0 hH0nn hHead hFloor hBudget

#assert_std3 bwenVerifiedSolverTier2Real
#assert_std3 bwenVerifiedSolverX64_tier2_spec
#assert_std3 bwenVerifiedSolverX64_tier2_block_convergence

end LeanQbe.T.Amd64.Examples.NativeNumOptTier2Conv
