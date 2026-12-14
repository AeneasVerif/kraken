/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallReuseWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckAbsF64Wp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckValWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckEvalWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckResGuardWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckAdWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckKrawWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckMainWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk`, `QbeUnit`, `@[interp_realization]`, & `NativeProc`
  for Verified `SLVS1` Krawczyk Checker (`NumOpt/Slvs/Proofs/KrawczykCheckUnit.lean`)

Packages all `33` pure-GPR dual-arch (`Amd64` + `Arm64`) functions of
`NumOpt/Slvs/Src/KrawczykCheck.lean` (`slvs1_krawczyk_checker.h`) into:
* `slvs1KrawczykSegCert`: complete `33`-function `SegCert [] slvs1KrawczykFns slvs1KrawczykSpecs`
* `slvs1KrawczykMod_ok : ModuleOk slvs1KrawczykEnv slvs1KrawczykMod`
  (`33` functions, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`)
* `slvs1KrawczykUnit : QbeUnit` & `@[interp_realization] slvs1KrawczykInterpReal`
* `slvs1KrawczykAbi` / `slvs1Krawczyk_callSpec` / `slvs1KrawczykProc`: arch-free `NativeProc`
  linking `slvs1_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf, out_len)` to
  `Slvs1CheckBytesWitness` (which composes with `KrawczykBridge` for exact unique-root & residual
  soundness on both `Amd64` and `Arm64` `byteSem` realizations).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallReuseWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.AbsF64Wp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ValWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.EvalWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ResGuardWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.AdWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawWp
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.MainWp

/-! ## 1. Complete `33`-Function `SegCert`, `ModuleOk`, `QbeUnit`, & `@[interp_realization]` -/

private theorem has_of_own {Γ : Env} (hOwn : Env.Sat Γ slvs1KrawczykSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ slvs1KrawczykSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `33`-function `SegCert` for the verified `SLVS1` Krawczyk checker
(`0` externs, `0` exits, `<= std3`, `0 sorry`). -/
public theorem slvs1KrawczykSegCert :
    SegCert [] slvs1KrawczykFns slvs1KrawczykSpecs := by
  intro Γ _ hOwn
  have hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hFromRad : Γ.Has "slvs_ball_from_f64_rad" slvsBallFromF64RadSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAbsHi : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hDiv : Γ.Has "slvs_div_pow2_ceil" slvsDivPow2CeilSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "slvs_ball_inv" slvsBallInvSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hIsqrt : Γ.Has "slvs_isqrt_shl" slvsIsqrtShlSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hSqrt : Γ.Has "slvs_ball_sqrt" slvsBallSqrtSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvsBallAbsHiF64BitsSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hExpBytes : Γ.Has "slvs1_expected_bytes" slvs1ExpectedBytesSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hScrBytes : Γ.Has "slvs1_scratch_bytes" slvs1ScratchBytesSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hValDag : Γ.Has "slvs1_validate_dag" slvs1ValidateDagSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hValVars : Γ.Has "slvs1_validate_vars" slvs1ValidateVarsSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalNode : Γ.Has "slvs1_eval_node" slvs1EvalNodeSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalDag : Γ.Has "slvs1_eval_dag" slvs1EvalDagSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hChkRes : Γ.Has "slvs1_check_residuals" slvs1CheckResidualsSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hChkGuard : Γ.Has "slvs1_check_guards" slvs1CheckGuardsSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdNode : Γ.Has "slvs1_ad_node" slvs1AdNodeSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdCol : Γ.Has "slvs1_ad_column" slvs1AdColumnSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hAdJac : Γ.Has "slvs1_ad_jacobian" slvs1AdJacobianSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRowW : Γ.Has "slvs1_krawczyk_row_w" slvs1KrawczykRowWSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRj : Γ.Has "slvs1_krawczyk_rj" slvs1KrawczykRjSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hRowCheck : Γ.Has "slvs1_krawczyk_row_check" slvs1KrawczykRowCheckSpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  have hKrawVer : Γ.Has "slvs1_krawczyk_verify" slvs1KrawczykVerifySpec :=
    has_of_own hOwn (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, slvs1KrawczykFns, slvs1KrawczykSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_set_indet_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_pack_wp Γ hIndet⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_from_f64_bits_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_neg_wp Γ hIndet⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_sgn_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_add_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_sub_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_mul_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_brep_fb64_sqr_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_nonneg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_from_f64_rad_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_abs_hi_wp Γ hIndet hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_div_pow2_ceil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_inv_wp Γ hIndet hPack hDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_isqrt_shl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_sqrt_wp Γ hIndet hPack hIsqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs_ball_abs_hi_f64_bits_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_expected_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_scratch_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_validate_dag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_validate_vars_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_eval_node_wp Γ hFromF64 hFromRad hAdd hSub hMul hNeg hSqr hSgn
      hNonneg hInv hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_eval_dag_wp Γ hEvalNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_check_residuals_wp Γ hFromF64 hAbsHi hAbsBits hSub hNonneg⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_check_guards_wp Γ hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_ad_node_wp Γ hFromF64 hAdd hSub hMul hNeg hSqr hSgn hInv⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_ad_column_wp Γ hAdNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_ad_jacobian_wp Γ hAdCol⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_krawczyk_row_w_wp Γ hFromF64 hMul hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_krawczyk_rj_wp Γ hFromF64 hMul hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_krawczyk_row_check_wp Γ hRowW hRj hFromF64 hSub hNeg hAbsHi hAdd hMul
      hAbsBits hNonneg⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_krawczyk_verify_wp Γ hRowCheck⟩,
    ⟨⟨rfl, rfl, rfl⟩, slvs1_check_krawczyk_iv64_wp Γ hExpBytes hScrBytes hValDag hValVars hEvalDag
      hChkRes hChkGuard hAdJac hKrawVer⟩,
    trivial⟩

/-- Unconditional closed `33`-function `ModuleOk` for the verified `SLVS1` Krawczyk checker
(`<= std3`, `0 sorry`). -/
public theorem slvs1KrawczykMod_ok :
    ModuleOk slvs1KrawczykEnv slvs1KrawczykMod :=
  ModuleOk.ofCanonicalSigs slvs1KrawczykMod_checkAcyclic slvs1KrawczykMod_allFns_wf
    slvs1KrawczykSpecs_sigs fun Γ hSat => by
      rw [slvs1KrawczykFns_eq]
      exact slvs1KrawczykSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def slvs1KrawczykUnit : QbeUnit :=
  ⟨slvs1KrawczykMod, slvs1KrawczykEnv, slvs1KrawczykMod_ok⟩

/-- Certified interpreter realization of `slvs1KrawczykUnit`. -/
@[expose, interp_realization] public def slvs1KrawczykInterpReal :
    InterpRealization slvs1KrawczykUnit :=
  InterpRealization.ofUnit slvs1KrawczykUnit rfl

/-! ## 2. Arch-Free 6-Arg `NativeAbi`, `QbeCallSpec`, & Packaged `NativeProc` -/

/-- 6-argument C ABI for `slvs1_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf,
out_len)` reading back `outLen` bytes (`48` bytes = `Slvs1CertOut`) from `out_buf`. -/
@[expose] public def slvs1KrawczykAbi (scrLen : Nat) (outLen : Nat := 48) : NativeAbi :=
  NativeAbi.ofBufArgs
    #[.roPtrLen, .scratchPtrLen scrLen none, .scratchPtrLen outLen (some outLen)]

@[expose] public def slvs1KrawczykDom (scrLen : Nat) (outLen : Nat := 48) : NativeDom :=
  nativeArenaDom (slvs1KrawczykAbi scrLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `slvs1_check_krawczyk_iv64` linking `(rc, outBs)` directly to
`Slvs1CheckBytesWitness`. -/
@[expose] public def slvs1KrawczykPost : NativePost := fun ins obs =>
  ∀ (_ : 0 < ins.size), ∃ outBs : List UInt8,
    obs.outs = #[outBs] ∧ Slvs1CheckBytesWitness obs.rc ins[0] outBs

private theorem slvs1_check_krawczyk_iv64_mem :
    slvs1_check_krawczyk_iv64 ∈ slvs1KrawczykUnit.mod.fns := by
  change slvs1_check_krawczyk_iv64 ∈ slvs1KrawczykMod.fns
  rw [slvs1KrawczykFns_eq]; simp [slvs1KrawczykFns]

private theorem slvs1KrawczykEnv_sat : slvs1KrawczykEnv.Sat slvs1KrawczykSpecs :=
  Env.Sat.ofTable_self (by
    have hnd := Module.fns_namesNodup_of_checkAcyclic slvs1KrawczykMod_checkAcyclic
    rwa [names_eq_of_sigs_eq slvs1KrawczykSpecs_sigs])

private theorem slvs1KrawczykEnv_wp_check :
    ∀ xs m Q X, slvs1CheckKrawczykIv64Spec xs m Q X →
      Func.wp slvs1KrawczykEnv slvs1_check_krawczyk_iv64.body xs m Q X := by
  have hmem : slvs1_check_krawczyk_iv64 ∈ slvs1KrawczykMod.fns := slvs1_check_krawczyk_iv64_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (slvs1KrawczykMod_ok.fnsOk pre slvs1_check_krawczyk_iv64 post hsp).2.2
  have hhas : slvs1KrawczykEnv.Has "slvs1_check_krawczyk_iv64" slvs1CheckKrawczykIv64Spec :=
    has_of_own slvs1KrawczykEnv_sat (by simp [slvs1KrawczykSpecs]) (fun _ _ _ _ _ h => h)
  exact fun xs m Q X hs => hfn xs m Q X (hhas xs m Q X hs)

private theorem slvs1_arenaMatchesScratch_two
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

private theorem slvs1_elem0_le_sum {xs : List (List UInt8)} {b : List UInt8}
    (h : xs = b :: xs.tail) : b.length ≤ (xs.map List.length).sum := by
  rw [h]; simp

/-- Arch-free `QbeCallSpec` for `slvs1_check_krawczyk_iv64` under `slvs1KrawczykAbi`
(compatible with `InterpVM`, closed x86-64 `byteSem`, and closed Arm64 `byteSem`). -/
public theorem slvs1Krawczyk_callSpec (scrLen : Nat) (outLen : Nat := 48) :
    QbeCallSpec slvs1KrawczykUnit "slvs1_check_krawczyk_iv64"
      (slvs1KrawczykAbi scrLen outLen) (slvs1KrawczykDom scrLen outLen) slvs1KrawczykPost := by
  refine ⟨slvs1_check_krawczyk_iv64.body, slvs1_check_krawczyk_iv64_mem, ?_, fun _ h => h, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, slvs1KrawczykAbi,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  dsimp only [slvs1KrawczykDom, nativeArenaDom] at hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, slvs1KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum + (scrLen + outLen) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [slvs1KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
      NativeAbi.ofArgs] using hx
  obtain ⟨ps0, bs0, ps1, bs1, rfl, hbs0, hbs1⟩ := slvs1_arenaMatchesScratch_two hscr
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
      have := slvs1_elem0_le_sum hhd; omega
    have hm' : (bytes p0 ins[0] ⋆ bytes ps0 (List.replicate scrLen 0) ⋆
        bytes ps1 (List.replicate outLen 0) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem, bytes] at hm ⊢; rw [sep_emp, hbs0, hbs1] at hm; fperm hm
    have hmax : maxNativeArenaBytes < 2 ^ 60 := by unfold maxNativeArenaBytes; decide
    have hargs : nativeArgs ((p0, ins[0]) :: inRest) [(ps0, bs0), (ps1, bs1)]
        (slvs1KrawczykAbi scrLen outLen).args.toList =
        ⟨p0, BitVec.ofNat 64 (ins[0]).length, ps0, BitVec.ofNat 64 scrLen,
          ps1, BitVec.ofNat 64 outLen, ()⟩ := by
      simp [nativeArgs, slvs1KrawczykAbi, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs, evalNativeArg, List.getD, hbs0, hbs1]; rfl
    rw [hargs]
    refine slvs1KrawczykEnv_wp_check _ m _ _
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

/-- Packaged arch-free verified `NativeProc` for `slvs1_check_krawczyk_iv64`. -/
@[expose] public def slvs1KrawczykProc (scrLen : Nat) (outLen : Nat := 48) : NativeProc where
  unit := slvs1KrawczykUnit
  fn := "slvs1_check_krawczyk_iv64"
  abi := slvs1KrawczykAbi scrLen outLen
  dom := slvs1KrawczykDom scrLen outLen
  post := slvs1KrawczykPost
  spec := slvs1Krawczyk_callSpec scrLen outLen

#assert_std3 slvs1KrawczykSegCert
#assert_std3 slvs1KrawczykMod_ok
#assert_std3 slvs1KrawczykUnit
#assert_std3 slvs1KrawczykInterpReal
#assert_std3 slvs1Krawczyk_callSpec
#assert_std3 slvs1KrawczykProc

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
