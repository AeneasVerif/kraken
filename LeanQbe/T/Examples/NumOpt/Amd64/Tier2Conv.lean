/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Proc.Tier2
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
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
- `bwenVerifiedSolverX64_tier2_spec` / `bwenVerifiedSolverX64_tier2_arena_spec`
- `bwenVerifiedSolverX64_tier2_block_convergence` / `_arena` (**zero `hRun`!**)
- **`bwenVerifiedSolverX64_tier2_total_convergence`** (`Realization.exists_returns`, **zero
  `hRun`** — guaranteed halting + Tier-2 block convergence under closed x86-64 `byteSem`!)
- **`bwenVerifiedSolverX64_tier2_total_primal_dist_sq_le`**: guaranteed halting + sharp
  strong-convexity primal distance (`ρMin * ‖βOut - β*‖₂² ≤ 2 * tol`) over `[ArchimedeanField R]`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.Tier2Conv

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt.Amd64.Solver
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs

/-- Closed host-free x86-64 `byteSem` realization of `bwenVerifiedSolverTier2Unit` (`58` fns,
reusing `bwenVerifiedSolverCert` & `bwenVerifiedSolverImg` verbatim with zero re-linking!). -/
@[expose] public noncomputable def bwenVerifiedSolverTier2Real :
    Realization byteSem bwenVerifiedSolverTier2Unit :=
  realizeLinked_inlinePlan bwenVerifiedSolverTier2Unit numOptInlPlan bwenVerifiedSolverCert
    (by decide) bwenVerifiedSolverImg
    ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]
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

/-- Closed host-free **`hRun`-free** x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_verified_solve_arena` carrying Tier-2 disjoint-block convergence! -/
public theorem bwenVerifiedSolverX64_tier2_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverTier2ArenaPost workLen outLen) :=
  bwenVerifiedSolverTier2Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenVerifiedSolverTier2Arena_callSpec workLen outLen hout)

/-- **Closed Host-Free x86-64 Machine-Code Tier-2 Disjoint-Block Convergence (`<= std3`):** -/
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

/-- **`hRun`-Free Closed x86-64 Machine-Code Tier-2 Disjoint-Block Convergence (`<= std3`):** -/
public theorem bwenVerifiedSolverX64_tier2_block_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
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
  tier2_block_convergence_of_arena_post
    (CodeImage.post_of_returns (bwenVerifiedSolverX64_tier2_arena_spec workLen outLen hout)
      hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar
    hH0 hH0nn hHead hFloor hBudget

/-- **Closed x86-64 Total Termination + Tier-2 Disjoint-Block Convergence
(`bwenVerifiedSolverX64_tier2_total_convergence`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_tier2_total_convergence
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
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
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas βOut ∧
        ∃ sOut : Fin P.effNg → Rat,
          P.NormBounds βOut sOut ∧
          P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) := by
  obtain ⟨obs, hret, _, hpost⟩ := bwenVerifiedSolverTier2Real.exists_returns
    (P := bwenVerifiedSolverTier2ArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  exact ⟨obs, hret, tier2_block_convergence_of_arena_post hpost hi hpBytes hdecP haBytes
    houtFit hWorkFit hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar hH0 hH0nn hHead hFloor
    hBudget⟩

/-- **Closed x86-64 Total Termination + Tier-2 `[ArchimedeanField R]` Sharp Primal Distance
(`ρMin * ‖βOut - β*‖₂² ≤ 2 * tol`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_tier2_total_primal_dist_sq_le
    {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (Reg : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hminQ : ∀ (γ : RVec P.p) (s : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ s → P.unifiedObj βstar sStar ≤ P.unifiedObj γ s)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + Reg.E_cyc / (1 - Reg.q_blk) +
      (P.p : Rat) * Reg.E_step_blk + Reg.E_virt ≤ (Reg.ρMin / 2) * ratSq Reg.M_β)
    (hFloor : Reg.E_cyc / (1 - Reg.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : Reg.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        let tol := f64ValRat (vsolvEffTolBits aws)
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        ∀ (βStarR : Fin P.p → R) (sStarR : Fin P.effNg → R),
          P.BoxFeasR βStarR → P.NormBoundsR βStarR sStarR →
          (∀ z s, P.BoxFeasR z → P.NormBoundsR z s → P.objR βStarR sStarR ≤ P.objR z s) →
          ofRat (R := R) Reg.ρMin * normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / Reg.ρMin) := by
  obtain ⟨obs, hret, outBs, betaWs, houts, hbl, hbb, hfin, hbox, sOut, hsOut, hgap⟩ :=
    bwenVerifiedSolverX64_tier2_total_convergence (hout := hout) hdom hi hpBytes hdecP haBytes
      houtFit hWorkFit hngPos htolFin htolNN hMaxLt Reg hs0 hstar hsStar hH0 hH0nn hHead hFloor
      hBudget
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hrat : ∀ (γ : RVec P.p) (s : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ s →
        P.unifiedObj βOut sOut - P.unifiedObj γ s ≤ f64ValRat (vsolvEffTolBits aws) :=
    fun γ s hγ hs => by have := hminQ γ s hγ hs; grind
  exact ⟨obs, hret, outBs, betaWs, houts, hbl, hbb, hfin,
    fun βStarR sStarR hSR hsSR hminR =>
      P.primal_dist_sq_le_of_rat_opt hbox hsOut hrat hSR hsSR hminR Reg.hρMinPos Reg.hrhoLo⟩

/-! ## 2. Closed Host-Free x86-64 Tier-2 Guaranteed Dual-Gap Certification (`obs.rc = 1#64`) -/

/-- Closed host-free x86-64 `byteSem` realization of `bwenTier2DualGapUnit` reusing
`bwenVerifiedSolverCert` & `bwenVerifiedSolverImg` verbatim (zero re-linking!). -/
@[expose] public noncomputable def bwenTier2DualGapX64Real :
    Realization byteSem bwenTier2DualGapUnit :=
  realizeLinked_inlinePlan bwenTier2DualGapUnit numOptInlPlan bwenVerifiedSolverCert (by decide)
    bwenVerifiedSolverImg
    ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free **`hRun`-free** x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_verified_solve_arena` carrying guaranteed Tier-2 `obs.rc = 1#64` certification! -/
public theorem bwenVerifiedSolverX64_tier2_dual_gap_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenTier2DualGapArenaPost workLen outLen) :=
  bwenTier2DualGapX64Real.lift (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenTier2DualGapArena_callSpec workLen outLen hout)

/-- **Closed x86-64 Total Termination + Tier-2 Guaranteed Certified Optimality
(`bwenVerifiedSolverX64_tier2_total_certified_termination`, ZERO `hRun`, `<= std3`):**
For ANY admitted Tier-2 problem (`ELITIST_L12`, `GROUP_SGL`, `BWEN`, or heterogeneous block mix)
under `T2.BudgetOk`, there **EXISTS** a terminating x86-64 `byteSem` execution `obs` of
`bwenVerifiedSolverImg` at `"bwen_verified_solve_arena"` that halts with **`obs.rc = 1#64`**,
exact `UnifiedProb` primal-dual optimality, AND universal dual-sphere certification! -/
public theorem bwenVerifiedSolverX64_tier2_total_certified_termination
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
        let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        ∃ (sOut : Fin P.effNg → Rat) (θ : RVec P.n),
          P.BoxFeas βOut ∧ P.NormBounds βOut sOut ∧
          (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
            P.unifiedObj βOut sOut - P.unifiedObj β' s' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
          (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
            P.BoxFeas βstar → P.NormBounds βstar sStar →
            (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ →
              P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
            normSq (vecSub (P.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) := by
  obtain ⟨obs, hret, _, hpost⟩ := bwenTier2DualGapX64Real.exists_returns
    (P := bwenTier2DualGapArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  exact ⟨obs, hret, tier2_dual_gap_of_arena_post T2 hpost hi hpBytes hdecP haBytes
    houtFit hWorkFit hBudget⟩

/-- **Closed x86-64 Total Termination + Tier-2 `[ArchimedeanField R]` Certified Optimality &
Sharp Primal Distance (`bwenVerifiedSolverX64_tier2_total_certified_archimedean`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_tier2_total_certified_archimedean
    {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
        let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
        let tol := f64ValRat (vsolvEffTolBits aws)
        ∃ sR : Fin P.effNg → R,
          P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
          (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
            P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
          (∀ (βStarR : Fin P.p → R) (sStarR : Fin P.effNg → R),
            P.BoxFeasR βStarR → P.NormBoundsR βStarR sStarR →
            (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz → P.objR βStarR sStarR ≤ P.objR z sz) →
            ofRat (R := R) T2.R.ρMin * normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol) ∧
            normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / T2.R.ρMin)) := by
  obtain ⟨obs, hret, hrc, outBs, betaWs, houts, hbl, hbb, hfin, sOut, _, hbox, hsOut, hgap, _⟩ :=
    bwenVerifiedSolverX64_tier2_total_certified_termination (hout := hout) T2
      hdom hi hpBytes hdecP haBytes houtFit hWorkFit hBudget
  let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  refine ⟨obs, hret, hrc, outBs, betaWs, houts, hbl, hbb, hfin,
    fun g => ofRat (sOut g), (P.boxFeasR_ofRat_iff βOut).mpr hbox,
    (P.normBoundsR_ofRat_iff βOut sOut).mpr hsOut, fun β' s' hβ' hs' => ?_,
    fun βStarR sStarR hSR hsSR hminR =>
      P.primal_dist_sq_le_of_rat_opt hbox hsOut hgap hSR hsSR hminR T2.R.hρMinPos T2.R.hrhoLo⟩
  have hlift := P.lift_rat_opt_to_archimedean (R := R)
    (bound := P.unifiedObj βOut sOut - f64ValRat (vsolvEffTolBits aws))
    (fun γ sγ hγ hsγ => by have := hgap γ sγ hγ hsγ; grind) β' s' hβ' hs'
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat (vsolvEffTolBits aws)))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-P.objR β' s')
  rw [← sub_eq_add_neg, add_comm (P.objR β' s'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

#assert_std3 bwenVerifiedSolverTier2Real
#assert_std3 bwenVerifiedSolverX64_tier2_spec
#assert_std3 bwenVerifiedSolverX64_tier2_arena_spec
#assert_std3 bwenVerifiedSolverX64_tier2_block_convergence
#assert_std3 bwenVerifiedSolverX64_tier2_block_convergence_arena
#assert_std3 bwenVerifiedSolverX64_tier2_total_convergence
#assert_std3 bwenVerifiedSolverX64_tier2_total_primal_dist_sq_le
#assert_std3 bwenTier2DualGapX64Real
#assert_std3 bwenVerifiedSolverX64_tier2_dual_gap_arena_spec
#assert_std3 bwenVerifiedSolverX64_tier2_total_certified_termination
#assert_std3 bwenVerifiedSolverX64_tier2_total_certified_archimedean

end LeanQbe.T.Examples.NumOpt.Amd64.Tier2Conv
