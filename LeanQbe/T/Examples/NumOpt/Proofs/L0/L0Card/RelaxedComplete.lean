/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompCore
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualRescaleCertComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CoreHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DualAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.NodePropose
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopM
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntry
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPrimalKComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPoolComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedDualComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedProposeComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepD
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepC
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveArenaComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedComplete`: Closed 55-Function CR-3 Relaxed Completeness `ModuleOk`

Assembles the closed 55-function CR-3 relaxed completeness certificate for
`Src.L0CardSolver.bwenL0CardSolverMod` (`<= std3`, zero `sorry`, zero `maxHeartbeats`, zero
duplicated DFS/SolveArena FrameCalc!):
- Upgrades `bwen_coord_conj_hi_p` with `bwenCoordConjHiPGenCompSpec` (supports BOTH `ρ > 0`
  support-`K` AND `ρ = 0` Pure BSS!), reusing `dualGapIv64Cert` and `dualGapCheckerEntryCert`.
- Exports **`dfs_root_screen_psurv_wp`**: code-level root-screened `p_surv` DFS continuation
  terminating unconditionally under `st.nodesExplored + 2 * binomSum p_surv K - 1 ≤ maxNodes`
  (`≤ st.nodesExplored + 2 * (p_surv + 1)^K - 1`), completely independent of ambient `p ≤ 16384`.
- Exports **`bwen_l0_card_dfs_core_relaxed_wp`**, **`bwen_l0_card_solve_arena_relaxed_wp`**,
  **`bwenL0CardRelaxedModule_ok : ModuleOk bwenL0CardRelaxedEnv bwenL0CardSolverMod`**, and
  **`bwenL0CardRelaxedEnv_wp_solve_arena`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedComplete

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CoreHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopM
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepD
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepC
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPoolComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedTreeCoercive
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedProposeComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Upgraded 8-Function Checker Core Certificate (`bwenCoordConjHiPGenCompSpec`) -/

private theorem l0CardRelaxedCheckerCoreCert :
    SegCert dualGapIv64Specs checkerCoreFns l0CardRelaxedCheckerCoreSpecs := by
  intro Γ hIv hSat
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubHiC : "f64_sub_hi",
    (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivLoC : "f64_div_lo",
    (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiSpec f64DivHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hNormC : "iv_norm2_sq_f64", (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec)
    from hIv in dualGapIv64Specs
  has_spec hDotNormC : "iv_dot_and_norm_f64",
    (specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hEncPairC : "iv_norm_enclose_pair",
    (specOr ivNormEnclosePairSpec ivNormEnclosePairCompSpec) from hIv in dualGapIv64Specs
  has_spec hHalfC : "bwen_half_conj_hi", (specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec)
    from hSat in l0CardRelaxedCheckerCoreSpecs
  has_spec hCoord3 : "bwen_coord_conj_hi_p",
    (specOr bwenCoordConjHiPSpec (specOr bwenCoordConjHiPCompSpec bwenCoordConjHiPGenCompSpec))
    from hSat in l0CardRelaxedCheckerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec
    from hSat in l0CardRelaxedCheckerCoreSpecs
  has_spec hGrpConjC : "bwen_group_conj_hi", (specOr bwenGroupConjHiSpec bwenGroupConjHiCompSpec)
    from hSat in l0CardRelaxedCheckerCoreSpecs
  have hAddHi := has_of_specOr_left hAddHiC; have hAddHiComp := has_of_specOr_right hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC; have hSubLoComp := has_of_specOr_right hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left hMulLoC; have hMulLoComp := has_of_specOr_right hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC; have hMulHiComp := has_of_specOr_right hMulHiC
  have hDivLo := has_of_specOr_left hDivLoC
  have hDivHi := has_of_specOr_left hDivHiC; have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi := has_of_specOr_left hSqrtHiC; have hSqrtHiComp := has_of_specOr_right hSqrtHiC
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNorm := has_of_specOr_left hNormC; have hNormComp := has_of_specOr_right hNormC
  have hDotNorm := has_of_specOr_left hDotNormC; have hDotNormComp := has_of_specOr_right hDotNormC
  have hEncPair := has_of_specOr_left hEncPairC; have hEncPairComp := has_of_specOr_right hEncPairC
  have hHalf := has_of_specOr_left hHalfC; have hHalfComp := has_of_specOr_right hHalfC
  have hCoord := has_of_specOr_left hCoord3
  have hCoordComp := has_of_specOr_left (has_of_specOr_right hCoord3)
  have hGrpConj := has_of_specOr_left hGrpConjC; have hGrpConjComp := has_of_specOr_right hGrpConjC
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi)
      (bwen_half_conj_hi_comp_wp Γ hSubHiComp hMulLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf)
      (impl_of_specOr (bwen_coord_conj_hi_p_comp_wp Γ hSubHiComp hHalfComp)
        (bwen_coord_conj_hi_p_gen_comp_wp Γ hSubHiComp hHalfComp))),
    SpecEntry.Impl.of (bwen_group_is_pure_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm)
      (bwen_primal_upper_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hSqrtHiComp hDotNormComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hSqrtHi
        hDot hDotNorm hEncPair hCoord hPure)
      (bwen_group_conj_hi_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hDotComp hDotNorm hEncPairComp hCoordComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hGrpConj)
      (bwen_dual_lower_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hSqrtHiComp
        hDotComp hNormComp hGrpConjComp)),
    trivial⟩

private theorem relaxedCore_sat_dualGapCore {Γ : Env}
    (hCore : Γ.Sat l0CardRelaxedCheckerCoreSpecs) :
    Γ.Sat dualGapCheckerCoreSpecs := by
  intro e he
  simp only [dualGapCheckerCoreSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · intro xs m Q X hs
    refine hCore ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
      specOr bwenCoordConjHiPSpec (specOr bwenCoordConjHiPCompSpec bwenCoordConjHiPGenCompSpec),
      true⟩ (by simp [l0CardRelaxedCheckerCoreSpecs]) xs m Q X ?_
    rcases hs with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])
  · exact hCore _ (by simp [l0CardRelaxedCheckerCoreSpecs])

private theorem l0CardRelaxedCheckerEntryCert :
    SegCert (dualGapIv64Specs ++ l0CardRelaxedCheckerCoreSpecs) checkerEntryFns
      dualGapCheckerEntrySpecs := fun Γ hDeps hSat =>
  dualGapCheckerEntryCert Γ (Env.Sat.append hDeps.left (relaxedCore_sat_dualGapCore hDeps.right))
    hSat

/-! ## 2. Support-`K` Primal Upper Spec Wrapper & Relaxed Leaf Closer (`<= std3`) -/

private theorem bwen_l0_card_primal_upper_k_comp_spec_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec) :
    ∀ xs m Q X, bwenL0CardPrimalUpperKCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, K,
      lam0Ws, betaWs, w2nWs, out0, R,
      hm, hVal, hl0, hKp, hMl0NN, hMl0200, hMl0Bd, hlamL, hbetaL, hw2nL, hlamV, hbetaF,
      hBoxB, hCard, hQ⟩
  exact bwen_l0_card_primal_upper_k_comp_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi
    Rg M_lam0 K hm hVal hl0 hKp hMl0NN hMl0200 hMl0Bd hlamL hbetaL hw2nL hlamV hbetaF
    hBoxB hCard fun w2n' out' m' h1 h2 h3 h4 h5 h6 h7 _ => hQ w2n' out' m' h1 h2 h3 h4 h5 h6 h7

private theorem subHi_to_piecewise {U1 D_lo gap_hi : Rat}
    (h : gap_hi ≤ U1 - D_lo + 4 * u64 * (U1 - D_lo).abs + 4 * eta64) :
    (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
    (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64) := by
  constructor
  · intro hle
    have habs : (U1 - D_lo).abs = D_lo - U1 := by
      rw [rat_abs_eq (U1 - D_lo)]
      by_cases h0 : 0 ≤ U1 - D_lo
      · simp only [h0, ↓reduceIte]; grind
      · simp only [h0, ↓reduceIte]; grind
    have hu : 4 * u64 ≤ 1 := by
      unfold u64
      have h1 : (4 : Rat) * pow2Z (-53) = pow2Z (-51) := by
        rw [show (-51 : Int) = ((2 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_ofNat_eq 2]
        grind
      have h2 := pow2Z_le_of_le (show (-51 : Int) ≤ 0 by omega)
      rw [pow2Z_zero] at h2; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hu (by grind : 0 ≤ D_lo - U1)
    rw [habs] at h; grind
  · intro hlt
    have habs : (U1 - D_lo).abs = U1 - D_lo := by
      rw [rat_abs_eq (U1 - D_lo)]; simp only [show (0 : Rat) ≤ U1 - D_lo by grind, ↓reduceIte]
    rw [habs] at h; grind

private theorem leafBoxFeas_supportCount_le_K {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    (a : Fin P.p → NodeState) (hLeaf : ∀ j, a j ≠ .undec) {K : Nat}
    (hcard : nodeFixed1Count a ≤ K) {β : RVec P.p}
    (hBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β) :
    supportCount β ≤ K := by
  have hS :=
    leafBoxFeas_supportedOn (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a hLeaf hBox
  refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
  cases ha : a j with
  | fixed1 => rfl
  | undec => exact absurd ha (hLeaf j)
  | fixed0 =>
    have h0 := hS j (by unfold leafSupportMask; rw [ha]; rfl); simp [h0] at hj

/-- **CR-3 Relaxed Complete-Leaf Closer (`<= std3`):** Closes ANY complete leaf (`u = 0, k1 ≤ K`)
for BOTH Regime 1 (`ρ > 0` support-`K`) AND Regime 2 (`ρ = 0` Pure BSS RSC `μK > 0`), reusing
`dfs_comp_stepC_leaf_gen_wp` and `dfs_comp_stepD_leaf_gen_wp` with ZERO duplicated DFS FrameCalc! -/
public theorem dfs_relaxed_leaf_closer {Γ : Env}
    {probPtr lam0Ptr stPtr tol flags leafIters : BitVec 64} {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop}
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimalKC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperKCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConjKC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjKCompSpec)
    (hDualKC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerKCompSpec)
    (hProposeKC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeKCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true)
    (hSw1 : 1 ≤ (leafIters &&& l0CardSweepMask).toNat)
    (hSwMax : (leafIters &&& l0CardSweepMask).toNat ≤ l0CardMaxLeafIt)
    (hSwEx : ((leafIters &&& l0CardSweepExact) != 0#64) = exactCard)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 st0.cardK.toNat
      exactCard (f64ValRat tol) (leafIters &&& l0CardSweepMask).toNat) :
    DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R := by
  intro Q X sp1 jVal k1Val Jcd stN sbN mN hWfN hPtN hPoolLe hPoolFin hLeaf hk1LeK hNoZc hExK
    hMinOpen hInvOpen hmNFull hOut
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let K := st0.cardK.toNat
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let a := decodeAssign P.p sbN.curAssignBs
  let B_a := leafBwenProb Pl0 a
  let sweeps := (leafIters &&& l0CardSweepMask).toNat
  have hRhoSep : Rg.RhoWellSeparated := l0CardRelaxedLeafOk_rhoWellSep hOk
  refine ⟨fun bC1 tC1 _ =>
    let β' : RVec P.p := fun q => f64ValRat (bC1.getD q.val 0#64)
    let θ' : RVec P.n := fun i => f64ValRat (tC1.getD i.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (bC1.getD q.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (tC1.getD i.val 0#64) = true) ∧
    B_a.BoxFeas β' ∧
    (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) ∧
    (∃ β_ccd : RVec P.p,
      B_a.BoxFeas β_ccd ∧
      (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) ∧
      L0CardRelaxedCcdPost (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
        Rg M_lam0 K exactCard (f64ValRat tol) sweeps a β_ccd ∧
      B_a.obj β' - B_a.obj β_ccd ≤
        if exactCard then (3 / 8) * f64ValRat tol + l0CardNudgeErr Rg else 0),
    ?_, ?_⟩
  · intro Q' R' hmCall hPost
    exact hProposeKC (probPtr, lam0Ptr, stPtr, 0#64, leafIters, tol, ()) mN Q' X
      ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, K,
        lam0Ws, sbN.betaCandWs, sbN.thetaCandWs, sbN.rCandWs, sbN.curAssignBs,
        stN, R', hmCall, hVal, hkLeP, rfl, hPtN.2.2.2.2.2.2.2.2.2.2.2.trans hM1,
        hSw1, hSwMax, htolF, by rw [hSwEx]; exact hOk, hlamLen, hWfN.2.2.1, hWfN.2.2.2.1,
        hWfN.2.2.2.2.1, by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
        by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hStrLt, hLeaf, hk1LeK, hNoZc,
        fun bC1 tC1 rC1 mP hbCL htCL hrCL hmP h1 h2 h3 h4 h5 =>
          hPost bC1 tC1 rC1 mP hbCL htCL hrCL hmP ⟨h1, h2, h3, hSwEx ▸ h4, by
            rcases h5 with ⟨β_ccd, ha, hb, hc, hd⟩
            rw [hSwEx] at hc hd; exact ⟨β_ccd, ha, hb, hc, hd⟩⟩⟩
  · rintro bC1 tC1 rC1 mP hbCL htCL hrCL ⟨hBetaF, hThetaF, hβ'Box, hExNz,
      ⟨β_ccd, hβccdBox, hθClose, hCcdPost, hNudge⟩⟩ hmPFull
    let sbP : L0CardBufs := { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
    have hWfP : L0CardBufsWf P.n P.p 1 sbP :=
      ⟨hWfN.1, hWfN.2.1, hbCL, htCL, hrCL, hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1,
        hWfN.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.2⟩
    have hβ'Card :
        supportCount (fun q : Fin P.p => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) ≤ K :=
      leafBoxFeas_supportCount_le_K (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
        a hLeaf hk1LeK hβ'Box
    have hβccdCard : supportCount β_ccd ≤ K :=
      leafBoxFeas_supportCount_le_K (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
        a hLeaf hk1LeK hβccdBox
    have hThetaBd : ∀ i : Fin P.n,
        f64IsFinite (sbP.thetaCandWs.getD i.val 0#64) = true ∧
        (f64ValRat (sbP.thetaCandWs.getD i.val 0#64)).abs ≤
          l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β := fun i => by
      refine ⟨hThetaF i, ?_⟩
      dsimp only [sbP]
      have h1 := hθClose i
      have h2 : (B_a.res β_ccd i).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β :=
        leaf_res_abs_le_MrK (leafRegimeOf Pl0 Rg a) hβccdBox hβccdCard i
      have htri := rat_abs_add_le
        (f64ValRat (tC1.getD i.val 0#64) - B_a.res β_ccd i) (B_a.res β_ccd i)
      rw [show f64ValRat (tC1.getD i.val 0#64) - B_a.res β_ccd i + B_a.res β_ccd i =
        f64ValRat (tC1.getD i.val 0#64) by grind] at htri
      have hδLe : l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ≤
          l0LeafDeltaRMaxK K Rg.M_y Rg.M_X Rg.M_β := by
        have h := l0CardDriftK_le_max (K := K) (t := 0) Rg.hMy Rg.hMX Rg.hMβ
          (Nat.le_trans hkLeP hl0.2.2.1) (Nat.zero_le _)
        unfold l0CardDriftK at h; rw [ratPow_zero] at h; grind
      unfold l0LeafMrHatK; grind
    refine dfs_comp_stepC_leaf_gen_wp (Q := Q) (X := X) (hl0 := hl0) (hlo := hlo) (hhi := hhi)
      (hcurv := hcurv) (sbP := sbP) (jVal := jVal) (k1Val := k1Val) (screenOn := screenOn)
      (PrimalPost := fun pHi =>
        pHi ≤ Pl0.primalL0Obj (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) +
          l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
      hPoolInsC hVal hM1 rfl rfl rfl hExactDef rfl rfl hLeaf hk1LeK hExK
      hWfP hPtN hPoolLe hPoolFin hMinOpen hInvOpen hBetaF hβ'Box hExNz
      (fun Q' R' hBBox hmCall hPost =>
        hPrimalKC (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP Q' X
          ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, K,
            lam0Ws, sbP.betaCandWs, sbP.w2nWs, stN.cert, R', hmCall,
            hVal, hl0, hkLeP, hOk.1, hOk.2.1, hOk.2.2.1, hlamLen, hbCL, hWfP.2.2.2.2.2.1,
            hlamVal, hBetaF, hBBox, hβ'Card, fun w2n1 cert1 m1 hw2nL hm1 hF hBx hLo h890 hUb =>
              hPost w2n1 cert1 m1 hw2nL hm1 hF hBx hLo hUb h890⟩)
      (fun jAfter stC sbC mC hWfC hPtC hNodC hLen1 hFinC hMinEq hBe hTh hCur hStk
          hU1 hPub hP890 hInvC hmC =>
        let θ : RVec P.n := fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)
        dfs_comp_stepD_leaf_gen_wp (hl0 := hl0)
          (ConjPost := fun cjWs1 =>
            ∀ j : Fin P.p, decodeAssign P.p sbC.curAssignBs j ≠ .fixed0 →
              Pl0.conjCoord j (Pl0.xtVec θ j) ≤ f64ValRat (cjWs1.getD j.val 0#64) ∧
              f64ValRat (cjWs1.getD j.val 0#64) ≤ Pl0.conjCoord j (Pl0.xtVec θ j) +
                l0CardDualConjDeltaK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ)
          (DualPost := fun D_lo =>
            Pl0.nodeDualObj (decodeAssign P.p sbC.curAssignBs) θ -
              l0CardDualFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
          hSubHiC hM1 htolF rfl rfl rfl rfl rfl hWfC hPtC hLen1 hFinC
          (hMinEq ▸ hMinOpen.1) hInvC hU1 hP890
          (fun Q' R' hmCall hPost =>
            hConjKC (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ()) mC Q' X
              ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, K,
                sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC.cert, R', hmCall,
                hVal, hl0, hRhoSep, hkLeP, by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1, by rw [hTh]; exact hThetaBd, hPost⟩)
          (fun st1 cjWs1 m1 Q' R' _ hcjL hConj1 hConjTight hmCall hPost =>
            hDualKC (probPtr, lam0Ptr, stPtr, st0.cardK, 0#64, ()) m1 Q' X
              ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
                lam0Ws, sbC.thetaCandWs, cjWs1, sbC.curAssignBs, st1, R', hmCall,
                hVal, hOk.1, hOk.2.1, hOk.2.2.1, rfl, hlamLen, hWfC.2.2.2.1, hcjL,
                by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                hkLeP, hlamVal, by rw [hTh]; exact hThetaBd,
                by rw [hCur]; exact hLeaf, by rw [hCur]; exact hk1LeK, hConj1,
                fun j hf1 => hConjTight j (by rw [hf1]; decide), hPost⟩)
          (fun D_lo gap_hi hDloLb hgapLe => by
            dsimp only [θ] at hDloLb; rw [hCur, hTh] at hDloLb
            exact l0_card_relaxed_leaf_gap_closes Rg hOk a hLeaf hk1LeK hβccdBox hβ'Box
              hθClose hCcdPost hNudge hPub hU1 hDloLb (subHi_to_piecewise hgapLe))
          hmC
          (fun jOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
            hOut jOut stA sbA mA h1 h2 (h3.trans hNodC) h4 h5
              (by rw [h6, h7]; exact hFinC) (h8.trans hStk) h9 hmA))
      hmPFull

/-! ## 3. Code-Level Root-Screened `p_surv` Continuation, DFS Core & Solve Arena (`<= std3`) -/

/-- **Code-Level Root-Screened `p_surv` DFS Continuation (`<= std3`):**
From ANY post-root-screening DFS stack `[ν_root]` at `sp = 1` with `nodeUndecCount ν_root ≤ p_surv`,
the compiled C0 loop `dfsLoopSub` terminates unconditionally with `return true` and certified global
`tol`-optimality under ONLY `st2.nodesExplored + 2 * binomSum p_surv K - 1 ≤ maxNodes`
(`≤ st2.nodesExplored + 2 * (p_surv + 1)^K - 1`), completely independent of ambient `p ≤ 16384`! -/
public theorem dfs_root_screen_psurv_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters jInit : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p} {lam0Ws : List (BitVec 64)} {st0 st2 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {R : Mem 64 → Prop} {m2 : Mem 64} {p_surv : Nat}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalKC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperKCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjKC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjKCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualKC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerKCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeKC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeKCompSpec)
    (hVal : ValidatedProb ps pb P) (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hSw1 : 1 ≤ (leafIters &&& l0CardSweepMask).toNat)
    (hSwMax : (leafIters &&& l0CardSweepMask).toNat ≤ l0CardMaxLeafIt)
    (hSwEx : ((leafIters &&& l0CardSweepExact) != 0#64) = exactCard)
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 st0.cardK.toNat
      exactCard (f64ValRat tol) (leafIters &&& l0CardSweepMask).toNat)
    (hSurv : nodeUndecCount (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs 0) ≤ p_surv)
    (hBudgPsurv : st2.nodesExplored.toNat + (2 * binomSum p_surv st0.cardK.toNat - 1) ≤
      maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hDepth0 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1)
    (hWf1 : L0CardBufsWf P.n P.p 1 sb1) (hPt2 : L0CardPtEq st2 st0)
    (hPoolLe : st2.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p st2.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hMin0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb1
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st2 sb1 ⋆ R) m2)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters jInit) m2 := by
  have hPot := cardStackPotential_root_screen_le (K := st0.cardK.toNat)
    (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs 0) hSurv
  have hStk1 : decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1 =
      [decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs 0] := rfl
  exact dfs_comp_loop_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (β_feas := β_feas)
    (budgetCap := st2.nodesExplored.toNat + (2 * binomSum p_surv st0.cardK.toNat - 1))
    hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose
    (dfs_relaxed_leaf_closer (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) hSubHiC hPrimalKC hPoolInsC hConjKC hDualKC hProposeKC
      hVal hM1 hkLeP hlamLen hlamVal htolF hSw1 hSwMax hSwEx hExactDef hOk)
    hVal hM1 hkLeP hlamLen hlamVal htolF htolNN hBudgPsurv hFeasBox hFeasCard
    hpBV hkBV hmBV hStrDef hCapDef hExactDef hDepth0
    (by rw [hStk1]; omega) hWf1 hPt2 hPoolLe hPoolFin hMin0 hInitInv hm2Full hQ

/-- **CR-3 Relaxed DFS Core Completeness WP (`<= std3`):** Unconditional `return true` under
`2 * binomSum P.p K - 1 ≤ maxNodes` (`≤ 2 * (P.p + 1)^K - 1`) for BOTH Regime 1 (`ρ > 0`
support-`K`) AND Regime 2 (`ρ = 0` Pure BSS RSC `μK > 0`) up to `P.p ≤ 16384`,
`leaf_iters ≤ 2^32`! -/
public theorem bwen_l0_card_dfs_core_relaxed_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalKC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperKCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjKC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjKCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualKC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerKCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeKC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeKCompSpec) :
    ∀ xs m Q X, bwenL0CardDfsCoreRelaxedCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
      lam0Ws, st0, sb0, R, hm, hVal, hM1, hkLeP, hPoolLe0, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hPoolFin0, hPoolVal0, hBinomBd, hOk, hFeasBox, hFeasCard, hQ⟩
  have hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat := by
    rw [(cardTreeBound_eq_binom_and_le_pow P.p st0.cardK.toNat).1]; exact hBinomBd
  refine bwen_l0_card_dfs_core_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (β_feas := β_feas)
    hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose ?_ ?_
    hm hVal hM1 hkLeP hPoolLe0 hWf0 hlamLen hlamVal htolF htolNN hPoolFin0 hPoolVal0
    hBudgMax hFeasBox hFeasCard hQ
  · intro bW mZ Q' R' hbWL hbAll0 hmPrCall hPost
    have hBetaF0 : ∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true :=
      fun q => by rw [hbAll0 q]; exact f64IsFinite_zero
    have hBBox0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
        (fun q => f64ValRat (bW.getD q.val 0#64)) := fun q => by
      dsimp only; rw [hbAll0 q, f64ValRat_zero]
      have ⟨h1, h2, _⟩ := hl0.2.2.2 q
      rw [hlo q] at h1; rw [hhi q] at h2; exact ⟨h1, h2⟩
    have hCard0 : supportCount (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) ≤
        st0.cardK.toNat := by
      have h0 : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) = fun _ => 0 :=
        funext fun q => by rw [hbAll0 q, f64ValRat_zero]
      rw [h0, supportCount_zero]; exact Nat.zero_le _
    exact hPrimalKC (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mZ Q' X
      ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, st0.cardK.toNat,
        lam0Ws, bW, sb0.w2nWs, st0.cert, R', hmPrCall, hVal, hl0, hkLeP,
        hOk.1, hOk.2.1, hOk.2.2.1, hlamLen, hbWL, hWf0.2.2.2.2.2.1, hlamVal, hBetaF0,
        hBBox0, hCard0, fun w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0 _ _ =>
          hPost w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0⟩
  · intro li3 screenOn hli3Sw hli3Ex
    have hSwBd : 1 ≤ l0CardEffLeafIters flags ∧ l0CardEffLeafIters flags ≤ l0CardMaxLeafIt := by
      simp only [l0CardEffLeafIters, l0CardDefLeafIt, l0CardMaxLeafIt]; split <;> omega
    exact dfs_relaxed_leaf_closer (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) hSubHiC hPrimalKC hPoolInsC hConjKC hDualKC hProposeKC
      hVal hM1 hkLeP hlamLen hlamVal htolF
      (by rw [hli3Sw]; exact hSwBd.1) (by rw [hli3Sw]; exact hSwBd.2) hli3Ex rfl
      (by rw [hli3Sw]; exact hOk)

/-- **CR-3 Relaxed Arena Completeness WP (`<= std3`):** Proves BOTH soundness (`rc = 1#64 →
BwenL0CardBytesWitness`) AND guaranteed completeness (`BwenL0CardRelaxedPre → rc = 1#64`) for
`bwen_l0_card_solve_arena`! -/
public theorem bwen_l0_card_solve_arena_relaxed_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hDfsR : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreRelaxedCompSpec) :
    ∀ xs m Q X, bwenL0CardSolveArenaRelaxedCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hcNoWrap, hwNoWrap, hQ⟩
  refine bwen_l0_card_solve_arena_gen_wp Γ hParse hWork hVal hValC hPrimal hPoolIns hDfs
    hm hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap
    fun rc wBs' m' hL h01 hm' hWit hGen =>
      hQ rc wBs' m' hL h01 hm' hWit fun hRel => hGen ?_
  rcases hRel with ⟨pws, cws, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hPws, hcwsB, hdecP, htolF, htolNN, hFlagsPath0, hPoolM1Nat, hKLe,
    hPreShape, hlamVal, hwGeNeed, hwMod8, hBinomBd, hOk, hFeasBox, hFeasCard⟩
  exact ⟨pws, cws, P, lam0, hPws, hcwsB, hdecP, hl0, htolF, htolNN, hFlagsPath0, hPoolM1Nat,
    hKLe, hPreShape, hlamVal, hwGeNeed, hwMod8, fun maxNodes hmnEq =>
      fun probPtrW lam0Ptr stPtr ps2 pb2 lam0Ws st0 sb0 R' m0 Q' X' hm0 hValP _ hStM hStK
          hKLe' hPlenLe hWf0 hlam0L hlamVal' htolF' htolNN' hFin0 hValid0 hPost =>
        hDfsR (probPtrW, lam0Ptr, stPtr, cws.getD 0 0#64, maxNodes, cws.getD 2 0#64, ()) m0 Q' X'
          ⟨ps2, pb2, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
            lam0Ws, st0, sb0, R', hm0, hValP, hStM, hKLe', hPlenLe, hWf0,
            hlam0L, hlamVal', htolF', htolNN', hFin0, hValid0,
            by rw [hStK, hmnEq]; exact hBinomBd, by rw [hStK]; exact hOk, hFeasBox,
            by rw [hStK]; exact hFeasCard, hPost⟩⟩

/-! ## 4. Closed 55-Function CR-3 Relaxed Completeness `ModuleOk` (`<= std3`) -/

/-- Segment certificate for all 16 `bwen_l0_card_solver.h` functions under the CR-3 relaxed
completeness contracts (`<= std3`). -/
public theorem l0CardRelaxedSolverCert :
    SegCert l0CardRelaxedCheckerSpecs l0CardSolverFns l0CardRelaxedSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hAddLoBoth : Γ.Has "f64_add_lo" (specOr f64AddLoSpec f64AddLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_lo", [f64, f64], [f64],
      specOr f64AddLoSpec f64AddLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddLo := has_of_specOr_left hAddLoBoth
  have hAddLoC := has_of_specOr_right hAddLoBoth
  have hAddHiBoth : Γ.Has "f64_add_hi" (specOr f64AddHiSpec f64AddHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64],
      specOr f64AddHiSpec f64AddHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddHi := has_of_specOr_left hAddHiBoth
  have hAddHiC := has_of_specOr_right hAddHiBoth
  have hSubLoBoth : Γ.Has "f64_sub_lo" (specOr f64SubLoSpec f64SubLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64],
      specOr f64SubLoSpec f64SubLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubLo := has_of_specOr_left hSubLoBoth
  have hSubLoC := has_of_specOr_right hSubLoBoth
  have hSubHiBoth : Γ.Has "f64_sub_hi" (specOr f64SubHiSpec f64SubHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64],
      specOr f64SubHiSpec f64SubHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubHi := has_of_specOr_left hSubHiBoth
  have hSubHiC := has_of_specOr_right hSubHiBoth
  have hMulLoBoth : Γ.Has "f64_mul_lo" (specOr f64MulLoSpec f64MulLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64],
      specOr f64MulLoSpec f64MulLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hMulLo := has_of_specOr_left hMulLoBoth
  have hMulLoC := has_of_specOr_right hMulLoBoth
  have hMulHiBoth : Γ.Has "f64_mul_hi" (specOr f64MulHiSpec f64MulHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64],
      specOr f64MulHiSpec f64MulHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hMulHi := has_of_specOr_left hMulHiBoth
  have hMulHiC := has_of_specOr_right hMulHiBoth
  have hDotBoth : Γ.Has "iv_dot_f64" (specOr ivDotF64Spec ivDotF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool],
      specOr ivDotF64Spec ivDotF64CompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hDot := has_of_specOr_left hDotBoth
  have hDotC := has_of_specOr_right hDotBoth
  have hNormBoth : Γ.Has "iv_norm2_sq_f64" (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool],
      specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hNorm := has_of_specOr_left hNormBoth
  have hNormC := has_of_specOr_right hNormBoth
  have hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64],
      bwenProbBytesSizeSpec, true⟩) hCoreC (by simp [l0CardRelaxedCheckerCoreSpecs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool],
      bwenValidateProbSpec, true⟩) hCoreC (by simp [l0CardRelaxedCheckerCoreSpecs]) (by xfree)
  have hCoord3 : Γ.Has "bwen_coord_conj_hi_p"
      (specOr bwenCoordConjHiPSpec (specOr bwenCoordConjHiPCompSpec bwenCoordConjHiPGenCompSpec)) :=
    Env.Sat.has (e := ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
      specOr bwenCoordConjHiPSpec (specOr bwenCoordConjHiPCompSpec bwenCoordConjHiPGenCompSpec),
      true⟩) hCoreC (by simp [l0CardRelaxedCheckerCoreSpecs]) (by xfree)
  have hCoord := has_of_specOr_left hCoord3
  have hCoordGen := has_of_specOr_right (has_of_specOr_right hCoord3)
  have hWorkBytes : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64],
      bwenL0CardWorkBytesSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hValCardBoth : Γ.Has "bwen_l0_card_validate_prob"
      (specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
      specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hValCard := has_of_specOr_left hValCardBoth
  have hValCardC := has_of_specOr_right hValCardBoth
  have hPrimCardBoth : Γ.Has "bwen_l0_card_primal_upper"
      (specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperKCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
      specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperKCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hPrimCard := has_of_specOr_left hPrimCardBoth
  have hPrimCardKC := has_of_specOr_right hPrimCardBoth
  have hPoolInsBoth : Γ.Has "bwen_l0_card_pool_insert"
      (specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
      specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hPoolIns := has_of_specOr_left hPoolInsBoth
  have hPoolInsC := has_of_specOr_right hPoolInsBoth
  have hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool],
      bwenL0CardTryCloseLeafSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hConjBoth : Γ.Has "bwen_l0_card_compute_conj"
      (specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjKCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
      specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjKCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hConj := has_of_specOr_left hConjBoth
  have hConjKC := has_of_specOr_right hConjBoth
  have hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64],
      bwenL0CardSelectMuSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hDualBoth : Γ.Has "bwen_l0_card_node_dual_lower"
      (specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerKCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
      specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerKCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hDual := has_of_specOr_left hDualBoth
  have hDualKC := has_of_specOr_right hDualBoth
  have hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
      bwenL0CardScreenNodeSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hPropBoth : Γ.Has "bwen_l0_card_node_propose"
      (specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeKCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
      specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeKCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hProp := has_of_specOr_left hPropBoth
  have hPropKC := has_of_specOr_right hPropBoth
  have hDfsBoth : Γ.Has "bwen_l0_card_dfs_core"
      (specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreRelaxedCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
      specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreRelaxedCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hDfs := has_of_specOr_left hDfsBoth
  have hDfsR := has_of_specOr_right hDfsBoth
  have hParseArena : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
      bwenL0CardParseProbArenaSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  have hSolveArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec :=
    has_of_specOr_left (Env.Sat.has (e := ⟨"bwen_l0_card_solve_arena",
      [i64, i64, i64, i64, i64, i64], [i64],
      specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaRelaxedCompSpec, true⟩)
      hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree))
  have hPathArena : Γ.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardPathBytesSpec, true⟩) hSat (by simp [l0CardRelaxedSolverSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_l0_card_work_bytes_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_validate_prob_wp Γ hValidate)
      (bwen_l0_card_validate_prob_comp_wp Γ hValidate)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_primal_upper_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi)
      (bwen_l0_card_primal_upper_k_comp_spec_wp Γ hAddHiC hSubLoC hSubHiC hMulLoC hMulHiC)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_pool_insert_wp Γ)
      (bwen_l0_card_pool_insert_m1_comp_wp Γ)),
    SpecEntry.Impl.of (bwen_l0_card_try_close_leaf_wp Γ hSubHi),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_compute_conj_wp Γ hDot hCoord)
      (bwen_l0_card_compute_conj_k_comp_wp Γ hDotC hCoordGen)),
    SpecEntry.Impl.of (bwen_l0_card_select_mu_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_node_dual_lower_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi hDot hNorm)
      (bwen_l0_card_node_dual_lower_k_comp_wp Γ hAddLoC hAddHiC hSubLoC hMulHiC hDotC hNormC)),
    SpecEntry.Impl.of (bwen_l0_card_screen_node_wp Γ hAddLo hAddHi),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_node_propose_wp Γ)
      (bwen_l0_card_node_propose_k_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_dfs_core_wp Γ hSubHi hPrimCard hPoolIns hTryClose hConj hSelMu hDual hScreen
        hProp)
      (bwen_l0_card_dfs_core_relaxed_wp Γ hSubHi hSubHiC hPrimCard hPrimCardKC hPoolInsC hConj
        hConjKC hSelMu hDual hDualKC hScreen hProp hPropKC)),
    SpecEntry.Impl.of (SolveBytes.bwen_l0_card_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (impl_of_specOr
      (SolveBytes.bwen_l0_card_solve_arena_wp Γ hParseArena hWorkBytes hValCard hPrimCard hPoolIns
        hDfs)
      (bwen_l0_card_solve_arena_relaxed_wp Γ hParseArena hWorkBytes hValCard hValCardC hPrimCard
        hPoolIns hDfs hDfsR)),
    SpecEntry.Impl.of (SolveBytes.bwen_l0_card_solve_bytes_wp Γ hSolveArena),
    SpecEntry.Impl.of (bwen_l0_card_path_arena_wp Γ hParseArena hWorkBytes hValCard hDfs),
    SpecEntry.Impl.of (bwen_l0_card_path_bytes_wp Γ hPathArena),
    trivial⟩

/-- Complete 55-function `TableImpl` for `Src.L0CardSolver.bwenL0CardSolverMod` under
`bwenL0CardRelaxedSpecs`. -/
public theorem bwenL0CardRelaxedTableImpl (Γ : Env) (hSat : Γ.Sat bwenL0CardRelaxedSpecs) :
    TableImpl Γ Src.L0CardSolver.bwenL0CardSolverMod.fns bwenL0CardRelaxedSpecs := by
  have h1 := dualGapIv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := l0CardRelaxedCheckerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have h3 := l0CardRelaxedCheckerEntryCert Γ hSat.left.left hSat.left.right
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns l0CardRelaxedCheckerSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs (TableImpl.append_sigs h1 dualGapIv64Specs_sigs h2)
      (by simp [List.map_append, dualGapIv64Specs_sigs, l0CardRelaxedCheckerCoreSpecs_sigs]) h3
  have h4 := l0CardRelaxedSolverCert Γ hSat.left hSat.right
  rw [bwenL0CardSolverFns_eq]
  exact TableImpl.append_sigs hChk l0CardRelaxedCheckerSpecs_sigs h4

/-- **Closed 55-Function CR-3 Relaxed Completeness `ModuleOk` (`<= std3`):** -/
public theorem bwenL0CardRelaxedModule_ok :
    ModuleOk bwenL0CardRelaxedEnv Src.L0CardSolver.bwenL0CardSolverMod :=
  ModuleOk.ofCanonicalTrie bwenL0CardSolverMod_checkAcyclicTrie bwenL0CardSolverMod_allWf
    bwenL0CardRelaxedSpecs_names bwenL0CardRelaxedTableImpl

/-- Direct WP corollary for `bwen_l0_card_solve_arena` under `bwenL0CardRelaxedEnv` (`<= std3`). -/
public theorem bwenL0CardRelaxedEnv_wp_solve_arena :
    ∀ xs m Q X, bwenL0CardSolveArenaRelaxedCompSpec xs m Q X →
      Func.wp bwenL0CardRelaxedEnv Src.L0CardSolver.bwen_l0_card_solve_arena_body xs m Q X := by
  have hmem : Src.L0CardSolver.bwen_l0_card_solve_arena ∈
      Src.L0CardSolver.bwenL0CardSolverMod.fns := by
    rw [bwenL0CardSolverFns_eq]; simp [l0CardSolverFns]
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardRelaxedModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_solve_arena post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardRelaxedEnv_has_solve_arena xs m Q X hs)

#assert_std3 dfs_relaxed_leaf_closer
#assert_std3 dfs_root_screen_psurv_wp
#assert_std3 bwen_l0_card_dfs_core_relaxed_wp
#assert_std3 bwen_l0_card_solve_arena_relaxed_wp
#assert_std3 l0CardRelaxedSolverCert
#assert_std3 bwenL0CardRelaxedTableImpl
#assert_std3 bwenL0CardRelaxedModule_ok
#assert_std3 bwenL0CardRelaxedEnv_wp_solve_arena

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedComplete
