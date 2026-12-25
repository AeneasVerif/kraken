/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Core
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.SparsePrimal
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.PoolInsert
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Dot4Tile
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TilePrep
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStep
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckDualTile
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.EvalCjTop
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ApplyScreenOps
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTop
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.McPrepCuts
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.McFillCj
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepMulticut
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackBranch
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackBranchSos1
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackInfeas
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackInfeasBuffer
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.KktObbt
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepObbt
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ShardFrontier
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdInit
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdEval
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ReplayStream
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckBytes
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.L0CardChecker`: Closed 42-Function `ModuleOk` for `bwenL0CardCheckerMod`

Assembles all 18 `iv64.h` primitives (with `f64_sub_hi_wp_pos` and `iv_dot_norm_f64_wp_fin`
strengthenings) plus all 24 verified batched `B_tile = 16` `FIXED0`-skipping `EL0PS-1/2/4`
`L0C1` proof-tree checker functions (`bwen_l0_card_checker.h`) into:
- `l0c1Iv64Cert : SegCert [] iv64Fns l0c1Iv64Specs`
- `l0CardCheckerCert : SegCert l0c1Iv64Specs l0CardCheckerFns l0CardCheckerSpecs`
- `bwenL0CardCheckerTableImpl`
- `bwenL0CardCheckerModule_ok : ModuleOk bwenL0CardCheckerEnv bwenL0CardCheckerMod`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Core
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimal
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.PoolInsert
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Dot4Tile
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TilePrep
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStep
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckDualTile
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.EvalCjTop
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ApplyScreenOps
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTop
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McPrepCuts
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McFillCj
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepMulticut
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranch
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranchSos1
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeas
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeasBuffer
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.KktObbt
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepObbt
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ShardFrontier
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdInit
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEval
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayStream
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytes

private theorem has_f64SubHi_of_pos' {Γ : Env}
    (hPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec) : Γ.Has "f64_sub_hi" f64SubHiSpec := by
  intro ⟨a, b, ⟨⟩⟩ m Q X hQ
  exact hPos (a, b, ()) m Q X (fun r h => hQ r h.1)

/-- Segment certificate for the 18 `iv64.h` primitives under `l0c1Iv64Specs`. -/
public theorem l0c1Iv64Cert : SegCert [] iv64Fns l0c1Iv64Specs := by
  intro Γ _ hSat
  has_spec hUp : "f64_next_up", f64NextUpSpec from hSat in l0c1Iv64Specs
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hSat in l0c1Iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hSat in l0c1Iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hSat in l0c1Iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hSat in l0c1Iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hSat in l0c1Iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hSat in l0c1Iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hSat in l0c1Iv64Specs
  has_spec hNormErr : "iv_norm_dot_err_hi", ivNormDotErrHiSpec from hSat in l0c1Iv64Specs
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ), SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (f64_add_lo_wp Γ hDn), SpecEntry.Impl.of (f64_add_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sub_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sub_hi_wp_pos Γ hUp),
    SpecEntry.Impl.of (f64_mul_lo_wp Γ hDn), SpecEntry.Impl.of (f64_mul_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_div_lo_wp Γ hDn), SpecEntry.Impl.of (f64_div_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sqrt_hi_wp Γ hUp),
    SpecEntry.Impl.of (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi),
    SpecEntry.Impl.of (iv_norm2_sq_f64_wp Γ hDot),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp_fin Γ hAddHi hSubLo),
    SpecEntry.Impl.of (iv_dot_and_norm_f64_wp Γ),
    SpecEntry.Impl.of (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr), trivial⟩

/-- Segment certificate for all 24 `bwen_l0_card_checker.h` functions on top of `l0c1Iv64Specs`. -/
public theorem l0CardCheckerCert :
    SegCert l0c1Iv64Specs l0CardCheckerFns l0CardCheckerSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in l0c1Iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in l0c1Iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in l0c1Iv64Specs
  has_spec hSubHiPos : "f64_sub_hi", f64SubHiPosSpec from hIv in l0c1Iv64Specs
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos' hSubHiPos
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in l0c1Iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in l0c1Iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in l0c1Iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in l0c1Iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in l0c1Iv64Specs
  has_spec hNorm : "iv_norm2_sq_f64", ivNorm2SqF64Spec from hIv in l0c1Iv64Specs
  has_spec hDotNormFin : "iv_dot_norm_f64", ivDotNormF64FinSpec from hIv in l0c1Iv64Specs
  has_spec hDotAndNorm : "iv_dot_and_norm_f64", ivDotAndNormF64Spec from hIv in l0c1Iv64Specs
  has_spec hProbSz : "l0c1_prob_bytes_size", l0c1ProbBytesSizeSpec from hSat in l0CardCheckerSpecs
  has_spec hParse : "l0c1_parse_prob_bytes", l0c1ParseProbBytesSpec from hSat in l0CardCheckerSpecs
  has_spec hWorkBytes : "l0c1_work_bytes", l0c1WorkBytesSpec from hSat in l0CardCheckerSpecs
  has_spec hValidate : "l0c1_validate_prob", l0c1ValidateProbSpec from hSat in l0CardCheckerSpecs
  has_spec hHalf : "l0c1_half_conj_hi", bwenHalfConjHiSpec from hSat in l0CardCheckerSpecs
  has_spec hConj : "l0c1_coord_conj_hi", l0c1CoordConjHiSpec from hSat in l0CardCheckerSpecs
  has_spec hSparse : "l0c1_sparse_primal_upper", l0c1SparsePrimalUpperSpec
    from hSat in l0CardCheckerSpecs
  has_spec hPoolIns : "l0c1_pool_insert", l0c1PoolInsertSpec from hSat in l0CardCheckerSpecs
  has_spec hDot4 : "l0c1_dot4_tile", l0c1Dot4TileSpec from hSat in l0CardCheckerSpecs
  has_spec hPrep : "l0c1_tile_prep", l0c1TilePrepSpec from hSat in l0CardCheckerSpecs
  has_spec hColStep : "l0c1_tile_col_step", l0c1TileColStepSpec from hSat in l0CardCheckerSpecs
  has_spec hCheckTile : "l0c1_check_dual_tile", l0c1CheckDualTileSpec
    from hSat in l0CardCheckerSpecs
  has_spec hEvalCj : "l0c1_eval_cj_top", l0c1EvalCjTopSpec from hSat in l0CardCheckerSpecs
  has_spec hApplyScr : "l0c1_apply_screen_ops", l0c1ApplyScreenOpsSpec
    from hSat in l0CardCheckerSpecs
  has_spec hScreen : "l0c1_screen_top", l0c1ScreenTopSpec from hSat in l0CardCheckerSpecs
  has_spec hMcPrep : "l0c1_mc_prep_cuts", l0c1McPrepCutsSpec from hSat in l0CardCheckerSpecs
  has_spec hMcFill : "l0c1_mc_fill_cj", l0c1McFillCjSpec from hSat in l0CardCheckerSpecs
  has_spec hMulticut : "l0c1_step_multicut", l0c1StepMulticutSpec from hSat in l0CardCheckerSpecs
  has_spec hBranch : "l0c1_step_branch", l0c1StepBranchSpec from hSat in l0CardCheckerSpecs
  has_spec hSos1 : "l0c1_step_sos1", l0c1StepSos1Spec from hSat in l0CardCheckerSpecs
  has_spec hInfCol : "l0c1_step_infeas_collapse", l0c1StepInfeasCollapseSpec
    from hSat in l0CardCheckerSpecs
  has_spec hBufLeaf : "l0c1_step_buffer_leaf", l0c1StepBufferLeafSpec
    from hSat in l0CardCheckerSpecs
  has_spec hObbtNonneg : "l0c1_obbt_check_nonneg", l0c1ObbtCheckNonnegSpec
    from hSat in l0CardCheckerSpecs
  has_spec hObbtDualRad : "l0c1_obbt_dual_radius", l0c1ObbtDualRadiusSpec
    from hSat in l0CardCheckerSpecs
  has_spec hObbtApplyKkt : "l0c1_obbt_apply_kkt", l0c1ObbtApplyKktSpec
    from hSat in l0CardCheckerSpecs
  has_spec hStepObbtKkt : "l0c1_step_obbt_kkt", l0c1StepObbtKktSpec
    from hSat in l0CardCheckerSpecs
  has_spec hStepObbt : "l0c1_step_obbt", l0c1StepObbtSpec from hSat in l0CardCheckerSpecs
  has_spec hCertUnseenX : "l0c1_certify_unseen_x", l0c1CertifyUnseenXSpec
    from hSat in l0CardCheckerSpecs
  has_spec hInitRoot : "l0c1_init_root_node", l0c1InitRootNodeSpec
    from hSat in l0CardCheckerSpecs
  has_spec hDefer : "l0c1_step_frontier_defer", l0c1StepFrontierDeferSpec
    from hSat in l0CardCheckerSpecs
  has_spec hPsdExtra : "l0c1_psd_extra_bytes", l0c1PsdExtraBytesSpec
    from hSat in l0CardCheckerSpecs
  has_spec hPsdInit : "l0c1_psd_init", l0c1PsdInitSpec from hSat in l0CardCheckerSpecs
  has_spec hConjRho : "l0c1_coord_conj_hi_rho", l0c1CoordConjHiRhoSpec
    from hSat in l0CardCheckerSpecs
  has_spec hCheckSdd : "l0c1_psd_check_sdd", l0c1PsdCheckSddSpec from hSat in l0CardCheckerSpecs
  has_spec hStepNodePsd : "l0c1_step_node_psd", l0c1StepNodePsdSpec
    from hSat in l0CardCheckerSpecs
  has_spec hPsdFillCj : "l0c1_psd_fill_cj", l0c1PsdFillCjSpec from hSat in l0CardCheckerSpecs
  has_spec hFinishPrune : "l0c1_psd_finish_prune", l0c1PsdFinishPruneSpec
    from hSat in l0CardCheckerSpecs
  has_spec hReplay : "l0c1_replay_stream", l0c1ReplayStreamSpec from hSat in l0CardCheckerSpecs
  exact ⟨SpecEntry.Impl.of (l0c1_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (l0c1_parse_prob_bytes_wp Γ hProbSz),
    SpecEntry.Impl.of (l0c1_work_bytes_wp Γ),
    SpecEntry.Impl.of (l0c1_validate_prob_wp Γ),
    SpecEntry.Impl.of (l0c1_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi),
    SpecEntry.Impl.of (l0c1_coord_conj_hi_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (l0c1_sparse_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi
      hDotAndNorm),
    SpecEntry.Impl.of (l0c1_pool_insert_wp Γ),
    SpecEntry.Impl.of (l0c1_dot4_tile_wp Γ),
    SpecEntry.Impl.of (l0c1_tile_prep_wp Γ hSubLo hMulHi hSqrtHi hDot hNorm),
    SpecEntry.Impl.of (l0c1_tile_col_step_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi hSqrtHi
      hNorm hDotNormFin hConj hDot4),
    SpecEntry.Impl.of (l0c1_check_dual_tile_wp Γ hAddLo hAddHi hSubLo hSubHiPos hPrep hColStep),
    SpecEntry.Impl.of (l0c1_eval_cj_top_wp Γ hAddLo hAddHi hSubLo hSubHiPos hMulHi),
    SpecEntry.Impl.of (l0c1_apply_screen_ops_wp Γ hAddLo hAddHi hSubLo hSubHiPos),
    SpecEntry.Impl.of (l0c1_screen_top_wp Γ hAddHi hSubLo hMulHi hSqrtHi
      hDot hNorm hDotNormFin hConj hEvalCj hApplyScr),
    SpecEntry.Impl.of (l0c1_mc_prep_cuts_wp Γ hAddLo hSubLo hMulLo hMulHi hSqrtHi hDot hNorm),
    SpecEntry.Impl.of (l0c1_mc_fill_cj_wp Γ hAddHi hSubLo hMulHi hSqrtHi hNorm hDotNormFin
      hDot4 hConj),
    SpecEntry.Impl.of (l0c1_step_multicut_wp Γ hMcPrep hMcFill hEvalCj hApplyScr),
    SpecEntry.Impl.of (l0c1_step_branch_wp Γ),
    SpecEntry.Impl.of (l0c1_step_sos1_wp Γ),
    SpecEntry.Impl.of (l0c1_step_infeas_collapse_wp Γ),
    SpecEntry.Impl.of (l0c1_step_buffer_leaf_wp Γ),
    SpecEntry.Impl.of (l0c1_obbt_check_nonneg_wp Γ),
    SpecEntry.Impl.of (l0c1_obbt_dual_radius_wp Γ hAddHi hSubLo hMulHi hSqrtHi
      hDot hNorm hDotNormFin hConj hEvalCj),
    SpecEntry.Impl.of (l0c1_obbt_apply_kkt_wp Γ hAddHi hMulHi hDivHi hSqrtHi hDot hNorm),
    SpecEntry.Impl.of (l0c1_step_obbt_kkt_wp Γ hSubHi hObbtDualRad hObbtApplyKkt),
    SpecEntry.Impl.of (l0c1_step_obbt_wp Γ hAddHi hSubHi hMulHi hDivHi hSqrtHi
      hDot hNorm hObbtDualRad hStepObbtKkt),
    SpecEntry.Impl.of (l0c1_certify_unseen_x_wp Γ hNorm),
    SpecEntry.Impl.of (l0c1_init_root_node_wp Γ),
    SpecEntry.Impl.of (l0c1_step_frontier_defer_wp Γ),
    SpecEntry.Impl.of (l0c1_psd_extra_bytes_wp Γ),
    SpecEntry.Impl.of (l0c1_psd_init_wp Γ),
    SpecEntry.Impl.of (l0c1_coord_conj_hi_rho_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (l0c1_psd_check_sdd_wp (Γ := Γ) hAddLo hAddHi hSubLo hSubHi hMulHi
      hDotNormFin),
    SpecEntry.Impl.of (l0c1_step_node_psd_wp (Γ := Γ) hSubLo hMulHi hDivHi hSqrtHi hNorm hDot
      hCheckSdd),
    SpecEntry.Impl.of (l0c1_psd_fill_cj_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
      hSqrtHi hNorm hDotNormFin hConjRho),
    SpecEntry.Impl.of (l0c1_psd_finish_prune_wp Γ),
    SpecEntry.Impl.of (l0c1_replay_stream_wp Γ hSparse hPoolIns hCheckTile hEvalCj hApplyScr
      hScreen hMulticut hBranch hSos1 hInfCol hBufLeaf hStepObbt hInitRoot hDefer
      hStepNodePsd hPsdFillCj hFinishPrune),
    SpecEntry.Impl.of (bwen_l0_card_check_bytes_wp Γ hSubLo hSubHi hMulHi hDivHi
      hWorkBytes hParse hValidate hObbtNonneg hPsdExtra hPsdInit hReplay hCertUnseenX),
    trivial⟩

/-- Complete 42-function `TableImpl` for `Src.L0CardChecker.bwenL0CardCheckerMod`. -/
public theorem bwenL0CardCheckerTableImpl (Γ : Env) (hSat : Γ.Sat bwenL0CardCheckerSpecs) :
    TableImpl Γ Src.L0CardChecker.bwenL0CardCheckerMod.fns bwenL0CardCheckerSpecs := by
  have h1 := l0c1Iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := l0CardCheckerCert Γ hSat.left hSat.right
  rw [bwenL0CardCheckerFns_eq]
  exact TableImpl.append_sigs h1 l0c1Iv64Specs_sigs h2

/-- **Closed 37-Function `ModuleOk` for `Src.L0CardChecker.bwenL0CardCheckerMod` (`<= std3`,
zero `sorry`).** -/
public theorem bwenL0CardCheckerModule_ok :
    ModuleOk bwenL0CardCheckerEnv Src.L0CardChecker.bwenL0CardCheckerMod :=
  ModuleOk.ofCanonicalTrie bwenL0CardCheckerMod_checkAcyclicTrie bwenL0CardCheckerMod_allWf
    bwenL0CardCheckerSpecs_names bwenL0CardCheckerTableImpl

#assert_std3 l0c1Iv64Cert
#assert_std3 l0CardCheckerCert
#assert_std3 bwenL0CardCheckerTableImpl
#assert_std3 bwenL0CardCheckerModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker
