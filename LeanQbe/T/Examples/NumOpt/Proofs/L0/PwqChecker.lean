/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Core
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPool
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Obbt
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Dual
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Screen
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Stack
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayStream
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytes
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.L0.PwqChecker`: Closed 36-Function `ModuleOk` for `bwenPwqL0CheckerMod`

Assembles all 18 `iv64.h` primitives (with `f64_mul_lo_wp_noPInf`, `f64_mul_hi_wp_noNInf`, and
`iv_dot_norm_f64_wp_fin_pwq` strengthenings) plus all 18 verified generalized piecewise-quadratic
`PWC1` proof-tree checker functions (`bwen_pwq_l0_checker.h`) into:
- `pwqIv64Cert : SegCert [] iv64Fns pwqIv64Specs`
- `pwqCheckerCert : SegCert pwqIv64Specs pwqCheckerFns pwqCheckerSpecs`
- `bwenPwqL0CheckerTableImpl`
- `bwenPwqL0CheckerModule_ok : ModuleOk bwenPwqL0CheckerEnv bwenPwqL0CheckerMod`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Core
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPool
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Obbt
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Dual
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Screen
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Stack
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayStream
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytes

/-- Segment certificate for the 18 `iv64.h` primitives under `pwqIv64Specs`. -/
public theorem pwqIv64Cert : SegCert [] iv64Fns pwqIv64Specs := by
  intro Γ _ hSat
  has_spec hUp : "f64_next_up", f64NextUpSpec from hSat in pwqIv64Specs
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hSat in pwqIv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hSat in pwqIv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hSat in pwqIv64Specs
  has_spec hMulHiNoNInf : "f64_mul_hi", f64MulHiNoNInfSpec from hSat in pwqIv64Specs
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := has_f64MulHi_of_noNInf hMulHiNoNInf
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hSat in pwqIv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hSat in pwqIv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hSat in pwqIv64Specs
  has_spec hNormErr : "iv_norm_dot_err_hi", ivNormDotErrHiSpec from hSat in pwqIv64Specs
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ), SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (f64_add_lo_wp Γ hDn), SpecEntry.Impl.of (f64_add_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sub_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sub_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_mul_lo_wp_noPInf Γ hDn),
    SpecEntry.Impl.of (f64_mul_hi_wp_noNInf Γ hUp),
    SpecEntry.Impl.of (f64_div_lo_wp Γ hDn), SpecEntry.Impl.of (f64_div_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sqrt_hi_wp Γ hUp),
    SpecEntry.Impl.of (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi),
    SpecEntry.Impl.of (iv_norm2_sq_f64_wp Γ hDot),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp_fin_pwq Γ hAddHi hSubLo),
    SpecEntry.Impl.of (iv_dot_and_norm_f64_wp Γ),
    SpecEntry.Impl.of (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr), trivial⟩

/-- Segment certificate for all 18 `bwen_pwq_l0_checker.h` functions on top of `pwqIv64Specs`. -/
public theorem pwqCheckerCert :
    SegCert pwqIv64Specs pwqCheckerFns pwqCheckerSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in pwqIv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in pwqIv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in pwqIv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in pwqIv64Specs
  has_spec hMulLoNoPInf : "f64_mul_lo", f64MulLoNoPInfSpec from hIv in pwqIv64Specs
  has_spec hMulHiNoNInf : "f64_mul_hi", f64MulHiNoNInfSpec from hIv in pwqIv64Specs
  have hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec := has_f64MulLo_of_noPInf hMulLoNoPInf
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := has_f64MulHi_of_noNInf hMulHiNoNInf
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in pwqIv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in pwqIv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in pwqIv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in pwqIv64Specs
  has_spec hNorm : "iv_norm2_sq_f64", ivNorm2SqF64Spec from hIv in pwqIv64Specs
  has_spec hDotNormFin : "iv_dot_norm_f64", pwqIvDotNormF64FinSpec from hIv in pwqIv64Specs
  has_spec hProbSz : "pwq1_prob_bytes_size", pwq1ProbBytesSizeSpec from hSat in pwqCheckerSpecs
  has_spec hWorkBytes : "pwq1_work_bytes", pwq1WorkBytesSpec from hSat in pwqCheckerSpecs
  has_spec hParse : "pwq1_parse_prob_bytes", pwq1ParseProbBytesSpec from hSat in pwqCheckerSpecs
  has_spec hValidate : "pwq1_validate_prob", pwq1ValidateProbSpec from hSat in pwqCheckerSpecs
  has_spec hPointF : "pwq1_point_f_hi", pwq1PointFHiSpec from hSat in pwqCheckerSpecs
  has_spec hHalf : "pwq1_half_conj_hi", pwq1HalfConjHiSpec from hSat in pwqCheckerSpecs
  has_spec hConj : "pwq1_coord_conj_hi", pwq1CoordConjHiSpec from hSat in pwqCheckerSpecs
  has_spec hSparse : "pwq1_sparse_primal_upper", pwq1SparsePrimalUpperSpec
    from hSat in pwqCheckerSpecs
  has_spec hPoolIns : "pwq1_pool_insert", pwq1PoolInsertSpec from hSat in pwqCheckerSpecs
  has_spec hDualFit : "pwq1_dual_fit_lo", pwq1DualFitLoSpec from hSat in pwqCheckerSpecs
  has_spec hEvalTop : "pwq1_eval_dual_top", pwq1EvalDualTopSpec from hSat in pwqCheckerSpecs
  has_spec hDualLeaf : "pwq1_step_dual_leaf", pwq1StepDualLeafSpec from hSat in pwqCheckerSpecs
  has_spec hScreen : "pwq1_step_screen", pwq1StepScreenSpec from hSat in pwqCheckerSpecs
  has_spec hBranch : "pwq1_step_branch_sos1", pwq1StepBranchSos1Spec from hSat in pwqCheckerSpecs
  has_spec hInfCol : "pwq1_step_infeas_collapse", pwq1StepInfeasCollapseSpec
    from hSat in pwqCheckerSpecs
  has_spec hObbt : "pwq1_step_obbt", pwq1StepObbtSpec from hSat in pwqCheckerSpecs
  has_spec hReplay : "pwq1_replay_stream", pwq1ReplayStreamSpec from hSat in pwqCheckerSpecs
  exact ⟨SpecEntry.Impl.of (pwq1_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (pwq1_work_bytes_wp Γ),
    SpecEntry.Impl.of (pwq1_parse_prob_bytes_wp Γ hProbSz),
    SpecEntry.Impl.of (pwq1_validate_prob_wp Γ),
    SpecEntry.Impl.of (pwq1_point_f_hi_wp Γ hSubHi hMulLoNoPInf hMulHiNoNInf hDivLo),
    SpecEntry.Impl.of (pwq1_half_conj_hi_wp Γ hSubHi hMulLoNoPInf hMulHiNoNInf hDivHi),
    SpecEntry.Impl.of (pwq1_coord_conj_hi_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (pwq1_sparse_primal_upper_wp Γ hAddHi hSubLo hSubHi hMulLoNoPInf
      hMulHiNoNInf hPointF),
    SpecEntry.Impl.of (pwq1_pool_insert_wp Γ),
    SpecEntry.Impl.of (pwq1_dual_fit_lo_wp Γ hAddHi hSubLo hMulLo hMulHi hDivHi hSqrtHi
      hDot hNorm),
    SpecEntry.Impl.of (pwq1_eval_dual_top_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi hSqrtHi
      hNorm hDotNormFin hConj hDualFit),
    SpecEntry.Impl.of (pwq1_step_dual_leaf_wp Γ hSubHi hEvalTop),
    SpecEntry.Impl.of (pwq1_step_screen_wp (Γ := Γ) hEvalTop hAddLo hAddHi hSubLo hSubHi),
    SpecEntry.Impl.of (pwq1_step_branch_sos1_wp (Γ := Γ)),
    SpecEntry.Impl.of (pwq1_step_infeas_collapse_wp (Γ := Γ)),
    SpecEntry.Impl.of (pwq1_step_obbt_wp Γ hAddLo hAddHi hMulLoNoPInf hMulHiNoNInf
      hDivHi hSqrtHi),
    SpecEntry.Impl.of (pwq1_replay_stream_wp Γ hSparse hPoolIns hBranch hInfCol
      hDualLeaf hScreen hObbt),
    SpecEntry.Impl.of (bwen_pwq_l0_check_bytes_wp Γ hSubLo hSubHi hMulHi hDivHi hNorm
      hWorkBytes hParse hValidate hReplay),
    trivial⟩

/-- Complete 36-function `TableImpl` for `Src.L0.PwqChecker.bwenPwqL0CheckerMod`. -/
public theorem bwenPwqL0CheckerTableImpl (Γ : Env) (hSat : Γ.Sat bwenPwqL0CheckerSpecs) :
    TableImpl Γ Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns bwenPwqL0CheckerSpecs := by
  have h1 := pwqIv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := pwqCheckerCert Γ hSat.left hSat.right
  rw [bwenPwqL0CheckerFns_eq]
  exact TableImpl.append_sigs h1 pwqIv64Specs_sigs h2

/-- **Closed 36-Function `ModuleOk` for `Src.L0.PwqChecker.bwenPwqL0CheckerMod` (`<= std3`,
zero `sorry`).** -/
public theorem bwenPwqL0CheckerModule_ok :
    ModuleOk bwenPwqL0CheckerEnv Src.L0.PwqChecker.bwenPwqL0CheckerMod :=
  ModuleOk.ofCanonicalTrie bwenPwqL0CheckerMod_checkAcyclicTrie bwenPwqL0CheckerMod_allWf
    bwenPwqL0CheckerSpecs_names bwenPwqL0CheckerTableImpl

#assert_std3 pwqIv64Cert
#assert_std3 pwqCheckerCert
#assert_std3 bwenPwqL0CheckerTableImpl
#assert_std3 bwenPwqL0CheckerModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker
