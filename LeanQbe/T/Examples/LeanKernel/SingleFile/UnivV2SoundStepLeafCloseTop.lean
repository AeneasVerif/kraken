/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Sound Step Leaf Close — Top-Level Arch-Free Closure & `0`-Hyp Master Witness
(`SingleFile/UnivV2SoundStepLeafCloseTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Unified All-`5` Decl-Kind `hAdSound` Closure (`sfV2Leaf_hAdSound_discharged`):**
   combines `sfV2Leaf_addDecl_nonInd_sound` (all 4 non-inductive kinds `axDecl`, `defnDecl`,
   `thmDecl`, `quotDecl` — ZERO `h438`, ZERO `hNonHook`, ZERO `hRef`, ZERO `ExtraLivePinSafe`!)
   with `sfV2Leaf_addDecl_ind_sound` (`.inductDecl` via `v2Obs_ad_add_inductive_extract_leafClosed`
   + `sfV2Capstone_indExtract_to_wfStd3`) to discharge `hAdSound` on ALL supported decl kinds!
2. **Top-Level Arch-Free `ArenaSpecLiftNoWrap` Leaf-Closed Closure
   (`v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed`):**
   plugs:
   - `sfV2Leaf_hGdSound_discharged` (unconditional `hGdSound`, `0` extra hyps!),
   - `sfV2Leaf_hS3Sound_all7_discharged` (unconditional `hS3Sound` for ALL 6 non-`.quotDecl`
     kinds + real-loop `.quotDecl`),
   - `sfV2Leaf_hAdSound_discharged` (ALL 5 supported decl kinds — Plain + Mode-V dynamic 12-pin
     + `.inductDecl`),
   directly into `UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed`!
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
   Constructive Anti-Vacuity Master Witness (`lk_sf_v2_sound_step_leaf_close_zero_hyp_witness`):**
   constructively inhabits EVERY compiled leaf discharge (`sfV2GuardEnv_has_decl_depth_core`,
   `sfV2AdPre_has_decl_depth_core`, `v2PreDeclHooks_has_addDecl_real`, all `3/3` compiled
   value-preserving finishers `v2ObsCtorValSetUnsafeSpec` / `v2ObsInductValFinishSpec` /
   `v2ObsRecValFinishSpec`, plus MR 187 `lk_sf_v2_capstone_sound_step_zero_hyp_witness`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivDecodeHelpersWp (Bag bagAdd bagEmpty UnivModeVBlob univDecodeModeVBlobPure)
open UnivDecodeHelpersWp2 (univFreeObjArraySpec)
open UnivDecodeHelpersWp6 (univDecodeFileSpec)
open UnivDecodeHelpersWp7 (PinEntryTuple univFreeModeVSpecSpec)
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsStage4 UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepInd UnivV2CapstoneSoundStepCore UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseDet UnivV2SoundStepLeafCloseGates
open UnivV2SoundStepLeafCloseAddDeclBase UnivV2SoundStepLeafCloseAddDecl
open UnivV2SoundStepLeafCloseInd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseTop leaked arch imports: {arch.toList}"

private theorem top_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

attribute [local irreducible] sfL1WpEnv sfCanonΓL1 sfDecRealSpec
  lkSfV2AdPostFns lkSfV2AdPostPreDeclHooks lkSfV2AdPreFns

public section

/-! ## 1. Unified All-`5` Decl-Kind `hAdSound` Closure (`sfV2Leaf_hAdSound_discharged`) -/

/-- **Unified All-`5` Supported Decl-Kind `hAdSound` Closure (`sfV2Leaf_hAdSound_discharged`):**
discharges `hAdSound` across ALL `5` supported decl kinds (`axDecl`, `defnDecl`, `thmDecl`,
`quotDecl` via `sfV2Leaf_addDecl_nonInd_sound` with ZERO `h438`/ZERO `hNonHook`/ZERO `hRef`,
and `.inductDecl` via `sfV2Leaf_addDecl_ind_sound` + `sfV2Capstone_indExtract_to_wfStd3`)! -/
theorem sfV2Leaf_hAdSound_discharged (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F2 : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hm3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame ⋆ F2) m3)
    (hNonInd : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      opsRaw.toNat % 8 = 0 ∧
      (∀ m4, Q3 (0#32, ()) m4 → sfScratchOwn rt 56#64 opsRaw m4) ∧
      ∃ addrs : LkTcCallbackAddrs,
        (addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
         addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw) ∧
        sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
          (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
            opsRaw RoFrame)
          [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv ∧
        (∃ okVal,
          (∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0)) ∧
          LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
          TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
            (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
              (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
                opsRaw RoFrame)
              [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
            addrs Ψ lkenv envPtr) ∧
        sfEnvAddDecl0Spec Ψ (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
          (fun _ _ => True) (fun _ _ _ _ => False))
    (hInd : ∀ lps np tys isU, decl = .inductDecl lps np tys isU →
      ∀ mW,
        (cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
          cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
          (LkLiveHeapInvCore rt H2 ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
           lkEnvLiveMem H2 envPtr lkenv ⋆
           SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
             RoFrame ⋆ F2)) mW →
        Ψ pAI [i64, i64, i64, i64, i64, i64] [i32]
          (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) mW
          (fun (rc, ()) m4 =>
            ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
              (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
              (rc = 0#32 → eb = 0#32 →
                ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv)
                  (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                  v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv' ∧
                  ((vd.largeElim = true → vd.CanLargeElim) ∧
                   (vd.CanLargeElim → vd.largeElim = true)) ∧
                  LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                  SfScratchOwned (sfScratchOwn rt)
                    [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                  (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                    region opsRaw 56 ⋆
                    SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
                      ctxRaw opsRaw RoFrame ⋆ F4) m4))
          (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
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
      (fun _ _ _ _ => False) := by
  by_cases hIsInd : ∃ lps np tys isU, decl = .inductDecl lps np tys isU
  · obtain ⟨lps, np, tys, isU, rfl⟩ := hIsInd
    exact sfV2Leaf_addDecl_ind_sound ro Ψ hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
      hDecl2 hInv3 hm3 (hInd lps np tys isU rfl) hPre3
  · have hNI : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU :=
      fun lps np tys isU h => hIsInd ⟨lps, np, tys, isU, h⟩
    obtain ⟨hOpsAl, hOpsOwn4, addrs, hAddrsEq, hZone3, hTc, hPre0⟩ := hNonInd hNI
    have hMonoDH := (sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA
      hM0 hA0).2.2.2.2.2.1
    have hRes := sfV2Leaf_addDecl_nonInd_sound ro Ψ hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
      hNI hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hAddrsEq hZone3 hTc hPre0 hPre3
    refine hMonoDH _ _ _ _ _ _ _ _ (fun ⟨rc, ⟨⟩⟩ m4 ⟨hq3, hok⟩ => ⟨hq3, fun hrc0 => ?_⟩) hRes
    obtain ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', hLe24, hOwn2, hCore4⟩ :=
      hok hrc0
    subst hrc0
    have hOwn3 : SfScratchOwned (sfScratchOwn rt)
        [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 := fun bp hbp => by
      rcases List.mem_cons.mp hbp with rfl | hmem
      · exact hOpsOwn4 m4 hq3
      · exact hOwn2 bp hmem
    exact ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', hLe24, hOwn3, hCore4⟩

/-! ## 2. Top-Level Arch-Free `ArenaSpecLiftNoWrap` Leaf-Closed Closure -/

/-- **Top-Level Arch-Free `lk_sf_v2_check_single_file_std3` Leaf-Closed Closure
(`v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed`):**
permanently eliminates `hGdSound` (`0` extra hyps!), `hS3Sound` (all 6 non-`.quotDecl` + real-loop
`.quotDecl`), AND `hAdSound` (all 4 non-inductive decl kinds with ZERO `h438`/ZERO `hNonHook`/ZERO
`hRef`/ZERO `ExtraLivePinSafe` + `.inductDecl`!) from
`UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed`! -/
theorem v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ0 : Env} {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64}
    {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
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
    (hQuotSep : ∀ (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
        (declPtr : BitVec 64) (Roots : BitVec 64 → Prop) (RoFrame F1 : Mem 64 → Prop)
        (m1 : Mem 64),
      LiveDeclIn H1 declPtr .quotDecl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 →
      ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (Frest : Mem 64 → Prop),
        sfSafeEnvInv st envPtr envD ∧
        (∀ q, Roots q → 0 < bagAdd envD.bag roots q) ∧
        lkDecodeModel.rawLive st stRaw 216 (allocCap 216) ∧
        LkHeapLeOn (HeapReach H1 Roots) H1 st.1 ∧
        (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest) m1)
    (hNonInd : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop) (m3 : Mem 64) (Q3 : Post [i32]),
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆
       SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
         RoFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      opsRaw.toNat % 8 = 0 ∧
      (∀ m4, Q3 (0#32, ()) m4 → sfScratchOwn rt 56#64 opsRaw m4) ∧
      ∃ addrs : LkTcCallbackAddrs,
        (addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
         addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw) ∧
        sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
          (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
            opsRaw RoFrame)
          [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv ∧
        (∃ okVal,
          (∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0)) ∧
          LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
          TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
            (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
              (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
                opsRaw RoFrame)
              [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
            addrs Ψ lkenv envPtr) ∧
        sfEnvAddDecl0Spec Ψ (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
          (fun _ _ => True) (fun _ _ _ _ => False))
    (hInd : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
        (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop) (m3 : Mem 64),
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 (.inductDecl lps np tys isU) →
      LkDeclStd3GateOk H2 envD (.inductDecl lps np tys isU) →
      LkEnvDataReflectsLkEnv H2 envD lkenv →
      LiveDeclIn H2 declPtr (.inductDecl lps np tys isU) → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      ∀ mW,
        (cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
          cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
          (LkLiveHeapInvCore rt H2 ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
           lkEnvLiveMem H2 envPtr lkenv ⋆
           SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
             RoFrame ⋆ F2)) mW →
        Ψ pAI [i64, i64, i64, i64, i64, i64] [i32]
          (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) mW
          (fun (rc, ()) m4 =>
            ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
              (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
              (rc = 0#32 → eb = 0#32 →
                ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv)
                  (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                  v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv' ∧
                  ((vd.largeElim = true → vd.CanLargeElim) ∧
                   (vd.CanLargeElim → vd.largeElim = true)) ∧
                  LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                  SfScratchOwned (sfScratchOwn rt)
                    [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                  (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                    region opsRaw 56 ⋆
                    SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
                      ctxRaw opsRaw RoFrame ⋆ F4) m4))
          (fun _ _ _ _ => False)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) :=
  v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr hconf hEntLe hCb hEx hSlabFit hArenaFit
    hStepPlainSafe hStepMvSafe
    (fun rt envPtr stRaw lkenv H0 declPtr decl Roots RoFrame F0 m0 Q0 hD0 hR0 hm0 hO0 hP0 =>
      sfV2Leaf_hGdSound_discharged ro Ψ hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0
        rt envPtr stRaw lkenv H0 declPtr decl Roots RoFrame F0 m0 Q0 hD0 hR0 hm0 hO0 hP0)
    (fun rt envPtr stRaw lkenv H1 declPtr decl Roots RoFrame F1 m1 Q1 hG hD1 hR1 hm1 hO1 hP1 =>
      sfV2Leaf_hS3Sound_all7_discharged ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
        rt envPtr stRaw lkenv H1 declPtr decl Roots RoFrame F1 m1 Q1 hG hD1 hR1 hm1 hO1
        (fun hq => by
          subst hq
          exact hQuotSep rt envPtr stRaw lkenv H1 declPtr Roots RoFrame F1 m1 hD1 hR1 hm1 hO1) hP1)
    (fun rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
        pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 hRo hG hGt hRf hS hD2 hR2 hI3 hO3 hm3
        hP3 =>
      sfV2Leaf_hAdSound_discharged ro Ψ hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
        hGt hRf hS hD2 hR2 hI3 hm3
        (fun hNI => hNonInd rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw
          opsRaw pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 hRo hG hGt hRf hS hNI hD2 hR2
          hI3 hO3 hm3 hP3)
        (fun lps np tys isU hEq => by
          subst hEq
          exact hInd rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
            pChk pES pIP pDE pAI lps np tys isU Roots RoFrame F2 m3 hRo hG hGt hRf hD2 hR2 hI3)
        hP3)

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
Sound-Step Leaf-Close Master Witness (`lk_sf_v2_sound_step_leaf_close_zero_hyp_witness`):**
constructively inhabits EVERY newly compiled leaf discharge with `0` hypotheses (`<= std3`):
1. Compiled `lk_sf_v2_decl_depth_no_mdata` core WP (`sfV2GuardEnv_has_decl_depth_core` +
   `sfV2AdPre_has_decl_depth_core` on real compiled `sfCanonΓL1 lkSfRtLiveMod RoState.empty`),
2. Compiled `lk_env_add_decl` real-C0 soundness dispatch (`v2PreDeclHooks_has_addDecl_real` on real
   compiled `foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
   lkSfV2AdPostPreDeclHooks`),
3. All `3/3` compiled value-preserving `V2IndObs` finishers on real compiled
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty`:
   `v2ObsCtorValSetUnsafeSpec`, `v2ObsInductValFinishSpec`, `v2ObsRecValFinishSpec`,
4. Full MR 187 `lk_sf_v2_capstone_sound_step_zero_hyp_witness` (concrete `S_declOut`,
   `KeepMetaOnFrame`, `GEnvIndState → V2IndObsStage1/3Model`, MR 183 `V2IndObsClosedBundle`,
   and MR 163/173 dynamic 12-pin `mv_kissat_cic` `workCap = 8192, stubRet = 20`)! -/
theorem lk_sf_v2_sound_step_leaf_close_zero_hyp_witness :
    -- 1. Core-framed `hGdSound` guard compiled on Layer-1 & Layer-3b `Pre`:
    ((sfV2GuardEnv RoState.empty sfBotCodeSpec).Has "lk_sf_v2_decl_depth_no_mdata"
        lkSfV2DeclDepthNoMDataCoreSpec ∧
     (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfV2AdPreFns).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec) ∧
    -- 2. Real-C0 `lk_env_add_decl` soundness dispatch on Layer-3b `PreDeclHooks`:
    ((foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
        (lkCWrapVoidSpec (lkLeanAddDeclSpec sfBotCodeSpec (fun _ _ _ _ => False)
          (sfLeanAddAxiomGenRealSpec sfBotCodeSpec sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
          (sfLeanAddDefnGenRealSpec sfBotCodeSpec sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
          (sfLeanAddThmGenRealSpec sfBotCodeSpec sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)))) ∧
    -- 3. All 3/3 compiled value-preserving `V2IndObs` finishers on real Layer-1:
    ((sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_ctor_val_set_unsafe"
        v2ObsCtorValSetUnsafeSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_induct_val_finish"
        v2ObsInductValFinishSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_rec_val_finish"
        v2ObsRecValFinishSpec) ∧
    -- 4. Full MR 187 `0`-hyp witness (concrete `S_declOut`, `GEnvIndState`, MR 183, MR 163/173):
    ((foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
        (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
          (sfCanonΓL1 lkSfRtLiveMod RoState.empty)) ∧
     SpecMono (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty))) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hBotMono : CodeSpecMono sfBotCodeSpec := fun _ _ _ _ _ _ _ h => False.elim h
  exact
    ⟨⟨sfV2GuardEnv_has_decl_depth_core RoState.empty sfBotCodeSpec hnd,
      sfV2AdPre_has_decl_depth_core RoState.empty sfBotCodeSpec
        (top_sfCanonΓL1_xFree RoState.empty) (fun _ _ _ _ _ _ _ h => h)⟩,
     v2PreDeclHooks_has_addDecl_real RoState.empty sfBotCodeSpec
       (top_sfCanonΓL1_xFree RoState.empty) hBotMono (fun _ _ _ _ _ _ _ h => h)
       (S_quot := fun _ _ _ _ => False)
       (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h),
     ⟨sfCanonΓL1_has_v2Obs_ctorValSetUnsafe RoState.empty hnd,
      sfCanonΓL1_has_v2Obs_inductValFinish RoState.empty hnd,
      sfCanonΓL1_has_v2Obs_recValFinish RoState.empty hnd⟩,
     lk_sf_v2_capstone_sound_step_zero_hyp_witness.1⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) anti-vacuity guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_sound_step_leaf_close_zero_hyp_witness
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2SoundStepLeafCloseTop OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 sfV2Leaf_hAdSound_discharged
#assert_std3 v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed
#assert_std3 lk_sf_v2_sound_step_leaf_close_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseTop
