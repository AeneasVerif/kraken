/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckBaseReuseWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckAbsF64Wp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckTrigBaseWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckSinCosWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckAtanAsinWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckValWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckEvalWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckResGuardWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckAdWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckKrawWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckMainWp
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk`, `QbeUnit`, `@[interp_realization]`, & `NativeProc`
  for Verified `SLVS2` Transcendental Krawczyk Checker (`NumOpt/Slvs/Proofs/Slvs2CheckUnit.lean`)

Packages all `56` pure-GPR dual-arch (`Amd64` + `Arm64`) functions of
`NumOpt/Slvs/Src/Slvs2KrawczykCheck.lean` (`slvs2_krawczyk_checker.h`, supporting all `13` opcodes
`CONST..SQUARE` + `SIN`, `COS`, `ASIN`, `ACOS` and 100% backward-compatible with `SLVS1` v1) into:
* `slvs2KrawczykSegCert`: complete `56`-function `SegCert [] slvs2KrawczykFns slvs2KrawczykSpecs`
* `slvs2KrawczykMod_ok : ModuleOk slvs2KrawczykEnv slvs2KrawczykMod`
  (`56` functions, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`)
* `slvs2KrawczykUnit : QbeUnit` & `@[interp_realization] slvs2KrawczykInterpReal`
* `slvs2KrawczykAbi` / `slvs2Krawczyk_callSpec` / `slvs2KrawczykProc`: arch-free `NativeProc`
  linking `slvs2_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf, out_len)` to
  `Slvs2CheckBytesWitness` (which composes with `Slvs2Bridge` for exact `CReal` unique-root,
  uniform Jacobian nonsingularity, exact `DOF = n - m`, and `#certifyBox` guard soundness on both
  `Amd64` and `Arm64` `byteSem` realizations).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2BaseReuseWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AbsF64Wp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigBaseWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2SinCosWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AtanAsinWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ValWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2EvalWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AdWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2MainWp

/-! ## 1. Module Structural Well-Formedness, Acyclicity, & Signature Matching -/

public theorem slvs2KrawczykFns_eq : slvs2KrawczykMod.fns = slvs2KrawczykFns := by
  c0_kernel_rfl

public theorem slvs2KrawczykMod_checkAcyclic : slvs2KrawczykMod.checkAcyclic = true := by
  decide +kernel

private theorem allFns_of_mem_slvs2 {P : Fn → Prop} :
    {fs : List Fn} → (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ (List.Mem.head _), allFns_of_mem_slvs2 fun f hf => h f (List.Mem.tail _ hf)⟩

public theorem slvs2KrawczykMod_allFns_wf : AllFns Fn.Wf slvs2KrawczykMod.fns :=
  allFns_of_mem_slvs2 fns_wf

public theorem slvs2KrawczykSpecs_sigs :
    slvs2KrawczykSpecs.map SpecEntry.sig = slvs2KrawczykMod.fns.map Fn.sig := by
  rw [slvs2KrawczykFns_eq]; rfl

/-! ## 2. Complete `56`-Function `SegCert`, `ModuleOk`, `QbeUnit`, & `@[interp_realization]` -/

private theorem has_of_own2 {Γ : Env} (hOwn : Env.Sat Γ slvs2KrawczykSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ slvs2KrawczykSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `56`-function `SegCert` for the verified `SLVS2` Krawczyk checker
(`0` externs, `0` exits, `<= std3`, `0 sorry`). -/
public theorem slvs2KrawczykSegCert :
    SegCert [] slvs2KrawczykFns slvs2KrawczykSpecs := by
  intro Γ _ hOwn
  have hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFromRad : Γ.Has "slvs_ball_from_f64_rad" slvs2BallFromF64RadSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hDiv : Γ.Has "slvs_div_pow2_ceil" slvs2DivPow2CeilSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hIsqrt : Γ.Has "slvs_isqrt_shl" slvs2IsqrtShlSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSqrt : Γ.Has "slvs_ball_sqrt" slvs2BallSqrtSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hErr : Γ.Has "slvs2_ball_err_from_abs" slvs2BallErrFromAbsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFromI64 : Γ.Has "slvs2_ball_from_i64" slvs2BallFromI64Spec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hUnit : Γ.Has "slvs2_ball_unit_interval" slvs2BallUnitIntervalSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hMidLt : Γ.Has "slvs2_ball_mid_lt_pow2" slvs2BallMidLtPow2Spec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRadLt : Γ.Has "slvs2_ball_rad_lt_pow2" slvs2BallRadLtPow2Spec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFloor : Γ.Has "slvs2_ball_mid_floor_i64" slvs2BallMidFloorI64Spec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAbsLt1 : Γ.Has "slvs2_ball_abs_lt_one" slvs2BallAbsLtOneSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hReduce : Γ.Has "slvs2_ball_sin_cos_reduce" slvs2BallSinCosReduceSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSinT : Γ.Has "slvs2_ball_sin_taylor" slvs2BallSinTaylorSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hCosT : Γ.Has "slvs2_ball_cos_taylor" slvs2BallCosTaylorSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSinCosCore : Γ.Has "slvs2_ball_sin_cos_core" slvs2BallSinCosCoreSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hHalve4 : Γ.Has "slvs2_ball_atan_halve4" slvs2BallAtanHalve4Spec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAtanT : Γ.Has "slvs2_ball_atan_taylor" slvs2BallAtanTaylorSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAtanPt : Γ.Has "slvs2_ball_atan_point" slvs2BallAtanPointSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAsinPt : Γ.Has "slvs2_ball_asin_point" slvs2BallAsinPointSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hHull : Γ.Has "slvs2_ball_hull" slvs2BallHullSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAsin : Γ.Has "slvs2_ball_asin" slvs2BallAsinSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAcos : Γ.Has "slvs2_ball_acos" slvs2BallAcosSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hExpBytes : Γ.Has "slvs2_expected_bytes" slvs2ExpectedBytesSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hScrBytes : Γ.Has "slvs2_scratch_bytes" slvs2ScratchBytesSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hValDag : Γ.Has "slvs2_validate_dag" slvs2ValidateDagSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hValVars : Γ.Has "slvs2_validate_vars" slvs2ValidateVarsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalTrig : Γ.Has "slvs2_eval_trig_node" slvs2EvalTrigNodeSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalNode : Γ.Has "slvs2_eval_node" slvs2EvalNodeSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalDag : Γ.Has "slvs2_eval_dag" slvs2EvalDagSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hChkRes : Γ.Has "slvs2_check_residuals" slvs2CheckResidualsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hChkGuard : Γ.Has "slvs2_check_guards" slvs2CheckGuardsSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdTrig : Γ.Has "slvs2_ad_trig_node" slvs2AdTrigNodeSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdNode : Γ.Has "slvs2_ad_node" slvs2AdNodeSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdCol : Γ.Has "slvs2_ad_column" slvs2AdColumnSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdJac : Γ.Has "slvs2_ad_jacobian" slvs2AdJacobianSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRowW : Γ.Has "slvs2_krawczyk_row_w" slvs2KrawczykRowWSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRj : Γ.Has "slvs2_krawczyk_rj" slvs2KrawczykRjSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRowCheck : Γ.Has "slvs2_krawczyk_row_check" slvs2KrawczykRowCheckSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hKrawVer : Γ.Has "slvs2_krawczyk_verify" slvs2KrawczykVerifySpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hChkHdr : Γ.Has "slvs2_check_header" slvs2CheckHeaderSpec :=
    has_of_own2 hOwn (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, slvs2KrawczykFns, slvs2KrawczykSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_set_indet_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_pack_wp Γ hIndet⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_from_f64_bits_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_neg_wp Γ hIndet⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_sgn_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_add_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_sub_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_mul_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_brep_fb64_sqr_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_nonneg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_from_f64_rad_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_abs_hi_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_div_pow2_ceil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_inv_wp Γ hIndet hPack hDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_isqrt_shl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_sqrt_wp Γ hIndet hPack hIsqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_abs_hi_f64_bits_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_err_from_abs_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_pack_signed_wp Γ hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_from_i64_wp Γ hPackS⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_unit_interval_wp Γ hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_mid_lt_pow2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_rad_lt_pow2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_mid_floor_i64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_abs_lt_one_wp Γ hFromF64 hSub hAdd hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_sin_cos_reduce_wp Γ hFromI64 hPackS hMul hSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_sin_taylor_wp Γ hFromI64 hInv hMul hSub hAdd hErr⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_cos_taylor_wp Γ hFromF64 hFromI64 hInv hMul hSub hAdd hErr⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_sin_cos_core_wp Γ hIndet hPack hFromF64 hNeg hAdd hMul hSqr hPackS
      hUnit hMidLt hRadLt hFloor hReduce hSinT hCosT⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_sin_cos_wp Γ hSinCosCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_atan_halve4_wp Γ hIndet hFromF64 hAdd hMul hSqr hInv hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_atan_taylor_wp Γ hIndet hFromF64 hSgn hAdd hSub hMul hSqr hInv
      hFromI64 hErr⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_atan_point_wp Γ hIndet hHalve4 hAtanT⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_asin_point_wp Γ hIndet hFromF64 hSgn hAdd hSub hMul hInv hSqrt
      hAtanPt⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_hull_wp Γ hIndet hFromF64 hAdd hSub hMul hErr⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_asin_wp Γ hIndet hPack hAdd hSub hPackS hAbsLt1 hAsinPt hHull⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ball_acos_wp Γ hIndet hSub hPackS hAsin⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_expected_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_scratch_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_validate_dag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_validate_vars_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_eval_trig_node_wp Γ hSinCosCore hAbsLt1 hAsin hAcos⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_eval_node_wp Γ hFromF64 hFromRad hAdd hSub hMul hNeg hSqr hSgn
      hNonneg hInv hSqrt hEvalTrig⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_eval_dag_wp Γ hEvalNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_check_residuals_wp Γ hFromF64 hAbsHi hAbsBits hSub hNonneg⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_check_guards_wp Γ hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ad_trig_node_wp Γ hFromF64 hSub hMul hNeg hSqr hSgn hInv hSqrt hAbsLt1
      hSinCosCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ad_node_wp Γ hFromF64 hAdd hSub hMul hNeg hSqr hSgn hInv hAdTrig⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ad_column_wp Γ hAdNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_ad_jacobian_wp Γ hAdCol⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_krawczyk_row_w_wp Γ hFromF64 hMul hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_krawczyk_rj_wp Γ hFromF64 hMul hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_krawczyk_row_check_wp Γ hRowW hRj hFromF64 hSub hNeg hAbsHi hAdd hMul
      hAbsBits hNonneg⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_krawczyk_verify_wp Γ hRowCheck⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_check_header_wp Γ hExpBytes⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs2_check_krawczyk_iv64_wp Γ hChkHdr hScrBytes hValDag hValVars hEvalDag
      hChkRes hChkGuard hAdJac hKrawVer⟩,
    trivial⟩

/-- Unconditional closed `56`-function `ModuleOk` for the verified `SLVS2` Krawczyk checker
(`<= std3`, `0 sorry`). -/
public theorem slvs2KrawczykMod_ok :
    ModuleOk slvs2KrawczykEnv slvs2KrawczykMod :=
  ModuleOk.ofCanonicalSigs slvs2KrawczykMod_checkAcyclic slvs2KrawczykMod_allFns_wf
    slvs2KrawczykSpecs_sigs fun Γ hSat => by
      rw [slvs2KrawczykFns_eq]
      exact slvs2KrawczykSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def slvs2KrawczykUnit : QbeUnit :=
  ⟨slvs2KrawczykMod, slvs2KrawczykEnv, slvs2KrawczykMod_ok⟩

/-- Certified interpreter realization of `slvs2KrawczykUnit`. -/
@[expose, interp_realization] public def slvs2KrawczykInterpReal :
    InterpRealization slvs2KrawczykUnit :=
  InterpRealization.ofUnit slvs2KrawczykUnit rfl

/-! ## 3. Arch-Free 6-Arg `NativeAbi`, `QbeCallSpec`, & Packaged `NativeProc` -/

/-- 6-argument C ABI for `slvs2_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf,
out_len)` reading back `outLen` bytes (`48` bytes = `Slvs1CertOut`) from `out_buf`. -/
@[expose] public def slvs2KrawczykAbi (scrLen : Nat) (outLen : Nat := 48) : NativeAbi :=
  NativeAbi.ofBufArgs
    #[.roPtrLen, .scratchPtrLen scrLen none, .scratchPtrLen outLen (some outLen)]

@[expose] public def slvs2KrawczykDom (scrLen : Nat) (outLen : Nat := 48) : NativeDom :=
  nativeArenaDom (slvs2KrawczykAbi scrLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `slvs2_check_krawczyk_iv64` linking `(rc, outBs)` directly to
`Slvs2CheckBytesWitness`. -/
@[expose] public def slvs2KrawczykPost : NativePost := fun ins obs =>
  ∀ (_ : 0 < ins.size), ∃ outBs : List UInt8,
    obs.outs = #[outBs] ∧ Slvs2CheckBytesWitness obs.rc ins[0] outBs

private theorem slvs2_check_krawczyk_iv64_mem :
    slvs2_check_krawczyk_iv64 ∈ slvs2KrawczykUnit.mod.fns := by
  change slvs2_check_krawczyk_iv64 ∈ slvs2KrawczykMod.fns
  rw [slvs2KrawczykFns_eq]; simp [slvs2KrawczykFns]

private theorem slvs2KrawczykEnv_sat : slvs2KrawczykEnv.Sat slvs2KrawczykSpecs :=
  Env.Sat.ofTable_self (by
    have hnd := Module.fns_namesNodup_of_checkAcyclic slvs2KrawczykMod_checkAcyclic
    rwa [names_eq_of_sigs_eq slvs2KrawczykSpecs_sigs])

private theorem slvs2KrawczykEnv_wp_check :
    ∀ xs m Q X, slvs2CheckKrawczykIv64Spec xs m Q X →
      Func.wp slvs2KrawczykEnv slvs2_check_krawczyk_iv64.body xs m Q X := by
  have hmem : slvs2_check_krawczyk_iv64 ∈ slvs2KrawczykMod.fns := slvs2_check_krawczyk_iv64_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (slvs2KrawczykMod_ok.fnsOk pre slvs2_check_krawczyk_iv64 post hsp).2.2
  have hhas : slvs2KrawczykEnv.Has "slvs2_check_krawczyk_iv64" slvs2CheckKrawczykIv64Spec :=
    has_of_own2 slvs2KrawczykEnv_sat (by simp [slvs2KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  exact fun xs m Q X hs => hfn xs m Q X (hhas xs m Q X hs)

private theorem slvs2_arenaMatchesScratch_two
    {scrBufs : List (BitVec 64 × List UInt8)} {scr0 scr1 : Nat}
    (hscr : ArenaMatchesScratch scrBufs #[scr0, scr1]) :
    ∃ ps0 bs0 ps1 bs1, scrBufs = [(ps0, bs0), (ps1, bs1)] ∧
      bs0 = List.replicate scr0 0 ∧ bs1 = List.replicate scr1 0 := by
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hlen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases scrBufs with _ | ⟨⟨ps0, bs0⟩, _ | ⟨⟨ps1, bs1⟩, scrRest⟩⟩
  · simp at hlen2
  · simp at hlen2
  · rcases scrRest with _ | ⟨_, _⟩
    · exact ⟨ps0, bs0, ps1, bs1, rfl,
        by simpa using hscrEq 0 (by simp), by simpa using hscrEq 1 (by simp)⟩
    · simp at hlen2

private theorem slvs2_elem0_le_sum {xs : List (List UInt8)} {b : List UInt8}
    (h : xs = b :: xs.tail) : b.length ≤ (xs.map List.length).sum := by
  rw [h]; simp

/-- Arch-free `QbeCallSpec` for `slvs2_check_krawczyk_iv64` under `slvs2KrawczykAbi`
(compatible with `InterpVM`, closed x86-64 `byteSem`, and closed Arm64 `byteSem`). -/
public theorem slvs2Krawczyk_callSpec (scrLen : Nat) (outLen : Nat := 48) :
    QbeCallSpec slvs2KrawczykUnit "slvs2_check_krawczyk_iv64"
      (slvs2KrawczykAbi scrLen outLen) (slvs2KrawczykDom scrLen outLen) slvs2KrawczykPost := by
  refine ⟨slvs2_check_krawczyk_iv64.body, slvs2_check_krawczyk_iv64_mem, ?_, fun _ h => h, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, slvs2KrawczykAbi,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  dsimp only [slvs2KrawczykDom, nativeArenaDom] at hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, slvs2KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum + (scrLen + outLen) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [slvs2KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
      NativeAbi.ofArgs] using hx
  obtain ⟨ps0, bs0, ps1, bs1, rfl, hbs0, hbs1⟩ := slvs2_arenaMatchesScratch_two hscr
  rcases hin with ⟨hinLen, hinEq⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · have hb0 : b0 = ins[0]'(Nat.lt_of_lt_of_le (by decide) hins1) :=
      hinEq 0 (Nat.lt_of_lt_of_le (by decide) hins1)
    clear hinLen hinEq; subst hb0
    have hlen0 : (ins[0]).length ≤ maxNativeArenaBytes := by
      have hhd : ins.toList = ins[0] :: ins.toList.tail := by
        cases htl : ins.toList with
        | nil =>
          have h0 : ins.size = 0 := by rw [← Array.length_toList, htl]; rfl
          omega
        | cons x xs =>
          have hx : x = ins[0] := by
            have hget : ins.toList[0]'(by rw [Array.length_toList]; omega) = ins[0] :=
              Array.getElem_toList (xs := ins) (i := 0) (by rw [Array.length_toList]; omega)
            simpa [htl] using hget
          simp [hx]
      have := slvs2_elem0_le_sum hhd; omega
    have hm' : (bytes p0 ins[0] ⋆ bytes ps0 (List.replicate scrLen 0) ⋆
        bytes ps1 (List.replicate outLen 0) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem, bytes] at hm ⊢; rw [sep_emp, hbs0, hbs1] at hm; fperm hm
    have hmax : maxNativeArenaBytes < 2 ^ 60 := by unfold maxNativeArenaBytes; decide
    have hargs : nativeArgs ((p0, ins[0]) :: inRest) [(ps0, bs0), (ps1, bs1)]
        (slvs2KrawczykAbi scrLen outLen).args.toList =
        ⟨p0, BitVec.ofNat 64 (ins[0]).length, ps0, BitVec.ofNat 64 scrLen,
          ps1, BitVec.ofNat 64 outLen, ()⟩ := by
      simp [nativeArgs, slvs2KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs, evalNativeArg, List.getD, hbs0, hbs1]; rfl
    rw [hargs]
    refine slvs2KrawczykEnv_wp_check _ m _ _
      ⟨ins[0], List.replicate scrLen 0, List.replicate outLen 0, arenaMem inRest, hm',
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by omega, by rw [List.length_replicate]; omega, by rw [List.length_replicate]; omega,
        fun rc scrBs' outBs' m' _ houtL' hmOut hWit => ?_⟩
    have houtEq : outBs'.length = outLen := by rwa [List.length_replicate] at houtL'
    have hle64 : outBs'.length ≤ 2 ^ 64 := by omega
    have hro : ArenaReadsOuts m' [(ps0, bs0), (ps1, bs1)] #[(1, outLen)] #[outBs'] :=
      ArenaReadsOuts.singleton (by
        have hOutSep : (Eq (outBs'.At ps1) ⋆
            (bytes p0 ins[0] ⋆ bytes ps0 scrBs' ⋆ arenaMem inRest)) m' := by
          dsimp only [bytes] at hmOut ⊢; fperm hmOut
        simpa [List.getD, houtEq] using loadBytes_sep_At hle64 hOutSep)
    exact ⟨#[outBs'], hro, fun _ => ⟨outBs', rfl, hWit⟩⟩

/-- Packaged arch-free verified `NativeProc` for `slvs2_check_krawczyk_iv64`. -/
@[expose] public def slvs2KrawczykProc (scrLen : Nat) (outLen : Nat := 48) : NativeProc where
  unit := slvs2KrawczykUnit
  fn := "slvs2_check_krawczyk_iv64"
  abi := slvs2KrawczykAbi scrLen outLen
  dom := slvs2KrawczykDom scrLen outLen
  post := slvs2KrawczykPost
  spec := slvs2Krawczyk_callSpec scrLen outLen

#assert_std3 slvs2KrawczykFns_eq
#assert_std3 slvs2KrawczykMod_checkAcyclic
#assert_std3 slvs2KrawczykMod_allFns_wf
#assert_std3 slvs2KrawczykSpecs_sigs
#assert_std3 slvs2KrawczykSegCert
#assert_std3 slvs2KrawczykMod_ok
#assert_std3 slvs2KrawczykUnit
#assert_std3 slvs2KrawczykInterpReal
#assert_std3 slvs2Krawczyk_callSpec
#assert_std3 slvs2KrawczykProc

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
