/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Sound Step — Arch-Free Plain & Mode-V Top Closure & `0`-Hyp Master Witness
(`SingleFile/UnivV2CapstoneSoundStepTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Exact Plain (`hooks = 0#64`) & Mode-V (`hooks = blk + 400#64`) `lkSfV2LoopStepSoundCastB`
   Closures:**
   - `sfV2Capstone_stepPlainSound`: directly produces `hStepPlainSound` over concrete
     `sfV2CapstoneDeclOutSpec ro Ψ Γ0` (`hDeclOutPre` = `0` hyps, `hOutM` = `EnvXFree Γ0`).
   - `sfV2Capstone_stepMvSound`: directly produces `hStepMvSound` (`hooks = blk + 400#64`) over
     concrete `sfV2CapstoneDeclOutSpec ro Ψ Γ0`.
2. **Dynamic 12-Pin MR 163/173 (`UnivV2PinFullLink`) -> `TcSoundOpsBCast` Wiring:**
   - `sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast`: chains `lkEnvBlobPinsMatch_kwPinBlob_to_passesPins`
     + `sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128` +
     `v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128` (taking
     `LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20)` inside `hCfgOf`, which pairs
     directly with MR 173's `lk_sf_v2_rodata_decode_verify_to_dyn_sound_M0_fl128`!).
3. **Top-Level Arch-Free `ArenaSpecLiftNoWrap` Closure
   (`v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed`):**
   - Directly plugs `S_declOut := sfV2CapstoneDeclOutSpec ro Ψ Γ0`, `sfV2CapstoneDeclOutSpec_mono`,
     `sfV2CapstoneDeclOutSpec_has`, `sfV2Capstone_stepPlainSound`, and `sfV2Capstone_stepMvSound`
     into `UnivV2DriverBodyCloseChain.v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe`,
     eliminating `S_declOut`, `hOutM`, `hDeclOutPre`, `hStepPlainSound`, and `hStepMvSound`!
4. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
   Constructive Anti-Vacuity Master Witness (`lk_sf_v2_capstone_sound_step_zero_hyp_witness`):**
   - Constructively inhabits concrete `sfV2CapstoneDeclOutSpec` (`hDeclOutPre` + `hOutM`),
     zero-`hNonHook`/zero-`h438`/zero-`hRef` gates, `sfV2Capstone_keepMetaOnFrame_ctxSt`,
     `sfMHeapFrameOk_real`, `GEnvIndState -> V2IndObsStage1Model/Stage3Model` on `False : Prop`,
     MR 183 `nv_univV2IndObsDischarge_zero_hyp`, AND MR 163/173
     `lk_sf_v2_pin_full_link_zero_hyp_witness` (`workCap = 8192`, `stubRet = 20`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivDecodeHelpersWp (bagEmpty UnivModeVBlob univDecodeModeVBlobPure)
open UnivDecodeHelpersWp2 (univFreeObjArraySpec)
open UnivDecodeHelpersWp6 (univDecodeFileSpec)
open UnivDecodeHelpersWp7 (PinEntryTuple univFreeModeVSpecSpec)
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeWitnessBase (witRt witEnvRaw)
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcCicRuntimeWpBase UnivTcEnvBridgeBase
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg sfRcReach)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3
open UnivTcFullCicCastEnv
open UnivTcStrictBridgeBase UnivModeVAccelStrictBase
open UnivSingleFileDeclLoop
open UnivKissat10ModeVStepsAccel (kissatUnsatBA kissatFuelBA)
open UnivGEnvIndBase
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2AccelSoundBase UnivV2AccelSoundL2Lift UnivV2AccelSoundTop
open UnivV2PinRoDecode UnivV2PinRoDecodeTop
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2PinDynWitness UnivV2PinFullLink
open UnivV2SimpleIndSoundWitness (witFalseLkIt)
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage12Witness UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepInd UnivV2CapstoneSoundStepCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneSoundStepTop leaked arch imports: {arch.toList}"

private theorem top_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fns
  exact foldFnEnv_xFree _ _ _ fns

attribute [local irreducible] sfCanonΓL1

public section

/-! ## 1. Plain (`hooks = 0#64`) & Mode-V (`hooks = blk + 400#64`) `lkSfV2LoopStepSoundCastB` -/

/-- **Plain-Mode (`hooks = 0#64`) Arch-Free `hStepPlainSound` Closure
(`sfV2Capstone_stepPlainSound`):** instantiates `sfV2Capstone_loopStepSoundCastB` at
`hooks = 0#64` over concrete `sfV2CapstoneDeclOutSpec ro Ψ Γ0`! -/
theorem sfV2Capstone_stepPlainSound (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (rt envPtr stRaw declsPtr : BitVec 64)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hGdSound : ∀ (lkenv : LkEnv) (H0 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32]),
      LiveDeclIn H0 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0 →
      lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
        (fun (gd, ()) m1 =>
          Q0 (gd, ()) m1 ∧
          (gd ≠ 2#32 → gd ≠ 0#32 →
            ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
              LkDeclGuardOk 64 decl ∧
              LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
              LiveDeclIn H1 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
        (fun _ _ _ _ => False))
    (hS3Sound : ∀ (lkenv : LkEnv) (H1 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      LkDeclGuardOk 64 decl → LiveDeclIn H1 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 →
      lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          Q1 (s3, ()) m2 ∧
          (s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD decl ∧
              LkEnvDataReflectsLkEnv H2 envD lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
        (fun _ _ _ _ => False))
    (hAdSound : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (sfV2CapstoneDeclOutSpec ro Ψ Γ0)
      rt 0#64 stRaw envPtr declsPtr 0#64 :=
  sfV2Capstone_loopStepSoundCastB ro Ψ rt envPtr stRaw declsPtr 0#64
    hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0 hGdSound hS3Sound hAdSound

/-- **Mode-V (`hooks = blk + 400#64`) Arch-Free `hStepMvSound` Closure
(`sfV2Capstone_stepMvSound`):** instantiates `sfV2Capstone_loopStepSoundCastB` at
`hooks = blk + 400#64` over concrete `sfV2CapstoneDeclOutSpec ro Ψ Γ0`! -/
theorem sfV2Capstone_stepMvSound (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (rt blk envPtr stRaw declsPtr : BitVec 64)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hGdSound : ∀ (lkenv : LkEnv) (H0 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32]),
      LiveDeclIn H0 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0 →
      lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
        (fun (gd, ()) m1 =>
          Q0 (gd, ()) m1 ∧
          (gd ≠ 2#32 → gd ≠ 0#32 →
            ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
              LkDeclGuardOk 64 decl ∧
              LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
              LiveDeclIn H1 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
        (fun _ _ _ _ => False))
    (hS3Sound : ∀ (lkenv : LkEnv) (H1 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      LkDeclGuardOk 64 decl → LiveDeclIn H1 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 →
      lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          Q1 (s3, ()) m2 ∧
          (s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD decl ∧
              LkEnvDataReflectsLkEnv H2 envD lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
        (fun _ _ _ _ => False))
    (hAdSound : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
        (blk + 400#64) ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (sfV2CapstoneDeclOutSpec ro Ψ Γ0)
      rt 0#64 stRaw envPtr declsPtr (blk + 400#64) :=
  sfV2Capstone_loopStepSoundCastB ro Ψ rt envPtr stRaw declsPtr (blk + 400#64)
    hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0 hGdSound hS3Sound hAdSound

/-! ## 2. Dynamic 12-Pin MR 163/173 (`UnivV2PinFullLink`) -> `TcSoundOpsBCast` Wiring -/

/-- **Dynamic 12-Pin MR 163/173 (`mv_kissat_cic`, `workCap = 8192`, `stubRet = 20`) ->
`TcSoundOpsBCast (fun k => k ≤ 8)` Closure (`sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast`):**
chains `lkEnvBlobPinsMatch_kwPinBlob_to_passesPins` +
`sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128` +
`v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128` (taking
`LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20)` inside `hCfgOf`, which pairs directly
with MR 173's `lk_sf_v2_rodata_decode_verify_to_dyn_sound_M0_fl128`!). -/
theorem sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okVal : List Nat → Prop} {symIdx : VExpr}
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {Ψ_ad : CodeSpecEnv} {envPtr tc : BitVec 64}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hMono : CodeSpecMono Ψ_ad)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2 Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2 Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        (∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
            (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
            (Δ : VLCtx) (lps : List LkName) (k : Nat)
            (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
            (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
            (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
          (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
          LkExtFramed A Fcall → LiveExprIn H e eE →
          cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
          raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
          SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
            (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
               fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
             region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
          (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
            (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
            (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
            LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
            (werr ≠ 0#32 → r = 0#64) →
            (werr = 0#32 → r ≠ 0#64 →
              LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) ∧
              (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
                V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r)) →
            SfStrictModeVCoreInv cfg fvSt H'
              (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
              headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
              (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
               TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc'
                 pi' cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
            Q (r, ()) m3) →
          lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
            (fun _ _ _ _ => False)) ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCheckCb : ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" t3 t1 (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hEnsureSortCb : ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" t3 t1 (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hIsPropCb : ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64}
        {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" t2 [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False))
    (hIsDefEqCb : ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" t3 [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) :
    TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ_ad lkenv envPtr := by
  let Γrec : Env := fun g a b xs m Q _ =>
    lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) g a b xs m Q
      (fun _ _ _ _ => False)
  refine v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128 (Γrec := Γrec) (tc := tc) (invH := invH)
    hMono (wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast).2.1 hmE hNonEmpty hDet
    (fun v => ?_) hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb
  obtain ⟨cfg, hTcEq, hCb, hs, hdI, hdE⟩ := hCfgOf v
  have h5 := sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128 deps api hL2Sub Ψexec ro cfg hTr
    hL1Le hΨM hΨLe hB hmE
    (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
        rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
      hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
        rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
        fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
          hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr
            (fun hw0 hr0 =>
              let ⟨hBlobM, hToHit⟩ := hhit hw0 hr0
              hToHit (lkEnvBlobPinsMatch_kwPinBlob_to_passesPins hBlobM)) hCore')
    hs hdI hdE hAd
  rw [← hTcEq]; exact h5.2.2.2.1

/-! ## 3. Arch-Free `ArenaSpecLiftNoWrap` Closure (`S_declOut`/`hOutM`/`hDeclOutPre`/`hStep*`) -/

/-- **Arch-Free Top-Level `lk_sf_v2_check_single_file_std3` Closure Eliminating ALL `5`
Soundness-Step Parameters (`v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed`):**
plugs `sfV2CapstoneDeclOutSpec ro Ψ Γ0` (`hDeclOutPre` = `0` hyps, `hOutM` = `EnvXFree Γ0`),
`sfV2Capstone_stepPlainSound`, and `sfV2Capstone_stepMvSound` directly into
`UnivV2DriverBodyCloseChain.v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe`! -/
theorem v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ0 : Env} {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64}
    {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64)
    (hStepPlainSafe : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec
            (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
              lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
          (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hGdSound : ∀ (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H0 : LkHeapMap)
        (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
        (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32]),
      LiveDeclIn H0 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0 →
      lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
        (fun (gd, ()) m1 =>
          Q0 (gd, ()) m1 ∧
          (gd ≠ 2#32 → gd ≠ 0#32 →
            ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
              LkDeclGuardOk 64 decl ∧
              LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
              LiveDeclIn H1 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
        (fun _ _ _ _ => False))
    (hS3Sound : ∀ (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
        (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
        (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      LkDeclGuardOk 64 decl → LiveDeclIn H1 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 →
      lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          Q1 (s3, ()) m2 ∧
          (s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD decl ∧
              LkEnvDataReflectsLkEnv H2 envD lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
        (fun _ _ _ _ => False))
    (hAdSound : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have hInM : SpecMono (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec
      lkSfV2CheckStd3DeclSpec c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :=
    lkSfV2CheckDeclHooksSpec_ext_mono lkSfV2DeclDepthNoMDataSpec_mono lkSfV2CheckStd3DeclSpec_mono
  exact v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe ro Ψ (Γ0 := Γ0)
    (S_declOut := sfV2CapstoneDeclOutSpec ro Ψ Γ0)
    hxb hInM (sfV2CapstoneDeclOutSpec_mono ro Ψ hxb) (sfV2CapstoneDeclOutSpec_has ro Ψ Γ0)
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr hconf hEntLe hCb hEx hSlabFit hArenaFit
    hStepPlainSafe
    (fun slabPtr envRaw stRaw declsPtr =>
      sfV2Capstone_stepPlainSound ro Ψ slabPtr envRaw stRaw declsPtr hxb hL1 hShortNm hGd
        hΨM hΨA hM0 hA0 (hGdSound slabPtr envRaw stRaw) (hS3Sound slabPtr envRaw stRaw)
        (hAdSound slabPtr envRaw stRaw 0#64))
    hStepMvSafe
    (fun slabPtr blk envRaw stRaw declsPtr =>
      sfV2Capstone_stepMvSound ro Ψ slabPtr blk envRaw stRaw declsPtr hxb hL1 hShortNm hGd
        hΨM hΨA hM0 hA0 (hGdSound slabPtr envRaw stRaw) (hS3Sound slabPtr envRaw stRaw)
        (hAdSound slabPtr envRaw stRaw (blk + 400#64)))

/-! ## 4. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
Arch-Free Capstone Sound-Step Master Witness (`lk_sf_v2_capstone_sound_step_zero_hyp_witness`):**
constructively inhabits ALL arch-free sound-step pillars with `0` hypotheses (`<= std3`):
1. Concrete `sfV2CapstoneDeclOutSpec` `hDeclOutPre` (`0` hyps!) + `hOutM` (`SpecMono`) on real
   compiled `sfCanonΓL1 lkSfRtLiveMod RoState.empty`,
2. Zero-hypothesis `KeepMetaOnFrame` (`sfV2Capstone_keepMetaOnFrame_ctxSt`) + `SfMHeapFrameOk`
   (`sfMHeapFrameOk_real`),
3. `GEnvIndState boundedHierarchy8 VBudget.empty Spec.VEnv.empty` -> `V2IndObsStage1Model.{10}` +
   `V2IndObsStage3Model.{10}` + `v2Obs_tyEquiv_of_hasTypeSynB` on `False : Prop` (`witFalseLkIt`),
4. Full MR 183 `V2IndObsClosedBundle` & live compiled `lk_sf_v2_ad_add_inductive` witness
   (`nv_univV2IndObsDischarge_zero_hyp`),
5. Full MR 163/173 `.rodata` -> decode -> verify -> 12-pin `mv_kissat_cic` (`workCap = 8192`,
   `stubRet = 20`) dynamic soundness witness (`lk_sf_v2_pin_full_link_zero_hyp_witness`)! -/
theorem lk_sf_v2_capstone_sound_step_zero_hyp_witness :
    -- 1. Concrete `S_declOut` (`hDeclOutPre` + `hOutM`) on real compiled Layer-1:
    ((foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty)) ∧
     SpecMono (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty))) ∧
    -- 2. Unconditional `KeepMetaOnFrame` + `SfMHeapFrameOk` (`0` hyps):
    (KeepMetaOnFrame witRt
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad witRt 0#64 witEnvRaw 0x2000#64 0#64
        0x3000#64 0x4000#64 emp)
      (SfScratchOwned (sfScratchOwn witRt) [(40#64, 0x3000#64), (216#64, 0x2000#64)]) ∧
     SfMHeapFrameOk witRt c0MheapMallocSpec c0MheapFreeSpec sfScratchPad (sfScratchOwn witRt)) ∧
    -- 3. Constructive `GEnvIndState` -> `V2IndObsStage1Model` & `V2IndObsStage3Model` on `False`:
    (V2IndObsStage1Model.{10} (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => True) ∧
     V2IndObsStage3Model.{10} (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) []
       witFalseLkIt [] [] .zero (fun _ => True) false false false) ∧
    -- 4. MR 183 constructive `V2IndObsClosedBundle` inhabitation on `False : Prop`:
    (∃ Γw, V2IndObsClosedBundle.{10} (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv)
      witRt 0#64 (.inductDecl [] 0 [witFalseLkIt] false) Γw) ∧
    -- 5. MR 163/173 dynamic 12-pin `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`) witness:
    (LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
     lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
     NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
       kissatWorkCap8K 20) := by
  have hxbL1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) :=
    top_sfCanonΓL1_xFree RoState.empty
  have hS0 : GEnvIndState boundedHierarchy8 VBudget.empty Spec.VEnv.empty :=
    gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hMod1 := v2Obs_stage1Model_of_gEnvIndState (lps := []) (okInd := fun _ => True)
    hS0 (fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _))
  have hMod3 := v2Obs_stage3Model_of_gEnvIndState (lkenv := ({} : LkEnv)) (lps := [])
    (lkIt := witFalseLkIt) (params := []) (indices := []) (resLvl := .zero)
    (okInd := fun _ => True) (isRecB := false) (isKB := false) (hasLEB := false)
    hS0 envFreshAligned_empty (fun _ _ _ => by simp [VLevel.eval])
    (fun {_ _ _ _} h1L _ => v2Obs_tyEquiv_of_hasTypeSynB (InBound := fun k => k ≤ 8)
      (budSub := VBudget.empty) (env := Spec.VEnv.empty) (lps := []) (params := [])
      (indices := []) (resLvl := .zero) (okInd := fun _ => True)
      (fun _ _ _ => ⟨.succ .zero, by simp [VLevel.eval], .sort trivial (by simp [VLevel.eval])⟩)
      h1L)
    (fun vCtors _ _ h3 _ _ _ c hc => by
      have hmap := h3.1; simp [witFalseLkIt] at hmap; subst hmap; cases hc)
    (fun _ => ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ _ => Or.inl rfl⟩)
  obtain ⟨_, _, _, _, _, hClW, _⟩ := nv_univV2IndObsDischarge_zero_hyp
  obtain ⟨_, ⟨hBlob, hPass, hSlab⟩, _⟩ := lk_sf_v2_pin_full_link_zero_hyp_witness
  exact ⟨⟨sfV2CapstoneDeclOutSpec_has RoState.empty sfBotCodeSpec
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty),
      sfV2CapstoneDeclOutSpec_mono RoState.empty sfBotCodeSpec
        (Γ0 := sfCanonΓL1 lkSfRtLiveMod RoState.empty) hxbL1⟩,
    ⟨sfV2Capstone_keepMetaOnFrame_ctxSt witRt 0#64 witEnvRaw 0x2000#64 0#64 0x3000#64 0x4000#64 emp,
      sfMHeapFrameOk_real witRt⟩,
    ⟨hMod1, hMod3⟩, hClW, ⟨hBlob, hPass, hSlab⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_capstone_sound_step_zero_hyp_witness
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneSoundStepTop OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 sfV2Capstone_stepPlainSound
#assert_std3 sfV2Capstone_stepMvSound
#assert_std3 sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast
#assert_std3 v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed
#assert_std3 lk_sf_v2_capstone_sound_step_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepTop
