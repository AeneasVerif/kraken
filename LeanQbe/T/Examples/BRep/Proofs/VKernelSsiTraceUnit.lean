/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceNewtonWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMarchWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceSplitFitWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Extension 3 `NativeBRepVKernelSsiTrace`
  (`BRep/Proofs/VKernelSsiTraceUnit.lean`)

Packages all `19` pure-GPR dual-arch (`Amd64` + `Arm64`) verified curved SSI curve tracer
functions from `BRep/Src/VKernelSsiTrace.lean` into:
* `brepVKernelSsiTraceSegCert`: whole-module `Env.SegCert`
* `brepVKernelSsiTraceMod_ok : ModuleOk brepVKernelSsiTraceEnv brepVKernelSsiTraceMod`
  (`19` functions: `6` exported + `13` internal helpers, `0` externs, `0` exits, `0` rodata,
  acyclic, `<= std3`, `0 sorry`)
* `brepVKernelSsiTraceUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelSsiTraceEnv : Env :=
  Env.ofTable vkstSpecs

public theorem brepVKernelSsiTraceMod_checkAcyclic :
    brepVKernelSsiTraceMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelSsiTrace_allFns_wf :
    AllFns Fn.Wf brepVKernelSsiTraceMod.fns := by
  simp only [AllFns, brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  exact ⟨
    brep_vkst_umul64_hi_wf, brep_vkst_mul128_hi_wf, brep_vkst_add_i128_wf,
    brep_vkst_sub_i128_wf, brep_vkst_mul_i128_i64_wf, brep_vkst_div_round_i128_wf,
    brep_vkst_isqrt64_wf, brep_vkst_floor_div_u64_wf, brep_vkst_check_surf_wf,
    brep_vkst_i128_abs_le_tol_wf, brep_vkst_eval_surf_grad_q_wf, brep_vkst_ssi_tangent_q_wf,
    brep_vkst_newton_axis_delta_wf, brep_vkst_newton_project_step_wf,
    brep_vkst_dot3_pos_wf, brep_vkst_predict_step_wf, brep_vkst_march_ssi_segment_wf,
    brep_vkst_detect_branch_and_split_wf, brep_vkst_fit_hermite_bezier_seg_wf,
    trivial⟩

public theorem brepVKernelSsiTraceSpecs_sigs :
    vkstSpecs.map SpecEntry.sig = brepVKernelSsiTraceMod.fns.map Fn.sig := by
  rfl

private theorem has_of_own_vkst {Γ : Env} (hOwn : Env.Sat Γ vkstSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ vkstSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

public theorem brepVKernelSsiTraceSegCert :
    SegCert [] brepVKernelSsiTrace_fns vkstSpecs := by
  intro Γ _ hOwn
  have hUmul : Γ.Has "brep_vkst_umul64_hi" vkstUmul64HiSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hMul128 : Γ.Has "brep_vkst_mul_i128_i64" vkstMulI128I64Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hDiv128 : Γ.Has "brep_vkst_div_round_i128" vkstDivRoundI128Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hSqrt : Γ.Has "brep_vkst_isqrt64" vkstIsqrt64Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hFdiv : Γ.Has "brep_vkst_floor_div_u64" vkstFloorDivU64Spec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hAxis : Γ.Has "brep_vkst_newton_axis_delta" vkstNewtonAxisDeltaSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hNewt : Γ.Has "brep_vkst_newton_project_step" vkstNewtonProjectStepSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hDot : Γ.Has "brep_vkst_dot3_pos" vkstDot3PosSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  have hPred : Γ.Has "brep_vkst_predict_step" vkstPredictStepSpec :=
    has_of_own_vkst hOwn (by simp [vkstSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepVKernelSsiTrace_fns, vkstSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkst_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_mul128_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_add_i128_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_sub_i128_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_mul_i128_i64_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_div_round_i128_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_isqrt64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_floor_div_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_i128_abs_le_tol_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_eval_surf_grad_q_wp Γ hChk hMulHi hAdd128 hSub128⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_ssi_tangent_q_wp Γ hEval hMulHi hAdd128⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_newton_axis_delta_wp Γ hMul128 hAdd128 hDiv128⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_newton_project_step_wp Γ hChk hMulHi hSub128 hMul128 hTol hEval hAxis⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_dot3_pos_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_predict_step_wp Γ hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_march_ssi_segment_wp Γ hChk hTol hEval hTan hNewt hDot hPred⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_detect_branch_and_split_wp Γ hChk hTan⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkst_fit_hermite_bezier_seg_wp Γ hFdiv⟩,
    trivial⟩

/-- Unconditional closed `19`-function `ModuleOk` for Extension 3 `NativeBRepVKernelSsiTrace`
(`<= std3`, `0 sorry`). -/
public theorem brepVKernelSsiTraceMod_ok :
    ModuleOk brepVKernelSsiTraceEnv brepVKernelSsiTraceMod :=
  ModuleOk.ofCanonicalSigs brepVKernelSsiTraceMod_checkAcyclic
    brepVKernelSsiTrace_allFns_wf brepVKernelSsiTraceSpecs_sigs
    fun Γ hSat => brepVKernelSsiTraceSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelSsiTraceUnit : QbeUnit :=
  ⟨brepVKernelSsiTraceMod, brepVKernelSsiTraceEnv, brepVKernelSsiTraceMod_ok⟩

#assert_std3 brepVKernelSsiTraceEnv
#assert_std3 brepVKernelSsiTraceMod_checkAcyclic
#assert_std3 brepVKernelSsiTrace_allFns_wf
#assert_std3 brepVKernelSsiTraceSpecs_sigs
#assert_std3 brepVKernelSsiTraceSegCert
#assert_std3 brepVKernelSsiTraceMod_ok
#assert_std3 brepVKernelSsiTraceUnit

end LeanQbe.T.Examples.BRep.Proofs
