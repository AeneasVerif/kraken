/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 13: Arch-Free Capstone
  & 3-Circuit 0-Hyp Witness (`SingleFile/UnivV2ArbCircuitDeclHooks`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`akf_checkDeclHooks_thm_liveKissat_sound`**:
   proves `sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i`
   (the exact `lk_sf_v2_check_decl_hooks` loop-step interface!) on `akfThmDecl (encodeBytes
     progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet`
   under **REAL LIVE Kissat Mode-V hooks (`hooks = blk + 400#64 ≠ 0#64`)** walking:
   - `lk_sf_v2_decl_depth_no_mdata(rt, dP, 64)`,
   - `lk_sf_v2_check_std3_decl(rt, 0, envRaw, dP)` (automatically discharging `RespectsStdHooks`!),
   - `c0_mheap_malloc(40)` (`ctxRaw`) + `c0_mheap_malloc(56)` (`opsRaw`),
   - `lk_env_add_decl` (conjoining Track A alignment safety + Track B LIVE Kissat
     `bv_solve_bytes_buf` HIT at unrestricted `kf = 128` + real `lean__env_store_const`),
   - `c0_mheap_free(opsRaw)` + `c0_mheap_free(ctxRaw)` (0 leaks, preserving `SfEnvLiveCore`),
   with **ZERO `hStore`, ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hJitExec`,
   ZERO `hTc4`, ZERO `hmE`, ZERO `hHook`**!
2. **`akf_arbCircuitDeclHooks_archFree_zero_hyp_witness`**:
   compile-time `MetaM`-verified `0`-hyp (`raw & whnf isForall = false`, every whnf conjunct
   non-trivial) arch-free 3-circuit master witness over `(envArbKissat, lkenvArbKissat)`
   certifying:
   - concrete Full-CIC `.thmDecl` (`akfThmDecl`) extension + consistency on
     `kissatXorSelfProgBytes` and `kissatUnsatProgBytes`, plus SAT negative control on
     `kissatSatProgBytes` claiming `20` (`rc ≠ 20` and `¬ IsDefEqCastB ...`), and
   - simultaneous constructive anti-vacuity inhabitation of runtime preconditions on all three
     `lkenvArbKissat` environments (`TrEnvCastB`, `EnvFreshAligned`, `lkSfEnvPassesPins`,
     `V2ArbKissatPinnedEnvRecsOk`, `KfEqEnvOk`, `AkfCacheInv` on empty `SfTcCaches`, `hPinCache`
     (`((0#32 : BitVec 32) &&& 0x100#32) = 0#32`), `RespectsStdHooks`, and `decodeLkmvBlob`)!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooks leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooks

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.DeclCicBridge
open Env.AddDeclProofs (lkAddDeclTcOpsMem)
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 ConcreteWitnesses KissatWitness NativeBinWpCore
  NativeBinWp NativeBinMulti
open FullWpCanon FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeBase (sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch lkSfV2CheckDeclHooksSpec
  lk_sf_v2_check_decl_hooks_wp)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsCodeSpecMono
  v2ObsCodeSpecAll v2Obs_envXFree_to_xMono)
open UnivV2IndObsHeader (v2Obs_cell_eq_of_sep)
open UnivV2IndObsWireBase (v2ObsWire_liveHeapInv_name_det v2ObsWire_liveHeapInv_cinfo_det)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks v2PreDeclHooks_conj)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec v2DeclDepthNoMDataSpec_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2EnvAddDeclNonIndSpec
  v2AdAlignTc4Safe v2AddDeclNonInd_preserves_align)
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches qi_envMatches_mono_on)
open UnivKissat10ModeVStepsAccel (kissatFuelBA)
open UnivKissatGEnvEnv (ocKissat10)
open UnivV2PinDynSem (kissatWorkCap8K lkSfEnvPassesPins)
open UnivV2LiveKissatFileBase (KfEqEnvOk)
open UnivV2LiveKissatDeclHooksSafe
open UnivV2LiveKissatDeclHooksSafeAd4 (kfMvBlkHookInv)
open UnivV2LiveKissatDeclHooksAlign (kfSafe_ad4_align_pin)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitKissatWitEnv
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache (akf_cacheInv_mono_on)
open UnivV2ArbCircuitDeclHooksStep
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

/-! ## 1. Private Helpers: `SfEnvLiveCore ↔ qi_envMatches`, `std3`, `malloc`/`free` -/

private def kfdhStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64]), ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32]), ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32]), ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32]), ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64]), ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64]), ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32]), ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32]), ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

private theorem kfdh_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64])) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ_ad Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ_ad Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hL1xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  let preStd3 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
  let ΓpreStd3 := foldFnEnv ro Ψ_ad Γ0 preStd3
  have hShortPre := hFoldPrev hxb hShortNm (by decide : "lk_v2_ind_mk_short_name" ∉
    preStd3.map Fn.name)
  have hS3 : (foldFnEnv ro Ψ_ad ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact hL1xFree _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ kfdhStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : kfdhStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD :
              kfdhStd3L1Callees.all (fun s => !(preStd3.map Fn.name).contains s.1) = true := by
            decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]; rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact hFoldPrev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (hL1xFree g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ_ad Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := kfdhStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree, foldFnEnv_append ro sfBotCodeSpec hL1xFree]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] List.mem_cons_self
      xs m Q X hGate
  have hSp : lkSfV2AdPostPreDeclHooks = preStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] := rfl
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb, foldFnEnv_append ro Ψ_ad hxb]
  exact hFoldPrev (fs := [lk_sf_v2_accel_cb]) (foldFnEnv_xFree _ _ _ _) hS3 (by decide)

private theorem kfdh_slots_of_liveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {R F_s : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hInv : LkLiveHeapInv rt H m)
    (hmEd : (ed.mem (H, ext) envRaw ⋆ R) m)
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m) :
    qi_envMatches H ed lkenv ∧ LkEnvDataReflectsLkEnv H ed lkenv := by
  obtain ⟨F_wf, hWf⟩ := UnivAddDeclOwned.sfEnvLiveCore_to_liveHeap_envWf hCore
  have hLhS : LkLiveHeapInv rt H_s m := ⟨_, by fperm hWf⟩
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by fperm hWf :
    (UnivAddDeclOwned.lkEnvLiveMemWf H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ F_wf)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, _, _, _, hSnd', hCmp', _, hmEL0⟩
  have hmEL : (lkEnvFullMem envRaw es' cap' len' tm' qi' tl' ver' 0#64 ug' ⋆
      (if cap' = 0#64 then emp
       else lkEnvSlots es' slots' ⋆
            region (es' + BitVec.ofNat 64 (cap'.toNat * 32))
              (allocCap (cap'.toNat * 32) - cap'.toNat * 32)) ⋆ Eq mREL) m := by
    have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨R, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        exact ⟨_, by have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  unfold lkEnvFullMem lkEnvStructMem at hRF hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : ed.slots = slots' := by
    by_cases hc0 : ed.cap = 0#64
    · exact (List.eq_nil_of_length_eq_zero (by rw [hSlLen, hc0]; rfl)).trans
        (List.eq_nil_of_length_eq_zero (by rw [hsl', ← hCap, hc0]; rfl)).symm
    · have hc0' : cap' ≠ 0#64 := hCap ▸ hc0
      simp only [hc0, ↓reduceIte] at hRF; simp only [hc0', ↓reduceIte] at hmEL; rw [← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop},
          s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
          s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1 h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h1) (by fperm h2)
            have e1 := eq64 (a := base + 8#64) (by fperm h1) (by fperm h2)
            have e2 := eq64 (a := base + 16#64) (by fperm h1) (by fperm h2)
            have e3 := eq64 (a := base + 24#64) (by fperm h1) (by fperm h2)
            subst e0 e1 e2 e3
            exact congrArg (List.cons _) (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  have hSndH : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    obtain ⟨nmS, ciS, hNmS, hHashS, hCiS, hCnS, hFindS⟩ := hSnd' ent (hSlEq ▸ hent) hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC; exact ⟨nmS, ciS, hNmH, hHashS, hCiH, hCnS, hFindS⟩
  have hCmpH : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hfd
    obtain ⟨ent, hent, hu, hNmS, hHashS, hCiS⟩ := hCmp' nm ci hfd
    have hentD : ent ∈ ed.slots := hSlEq.symm ▸ hent
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hentD; cases hentD
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hentD hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC; exact ⟨ent, hentD, hu, hNmH, hHashS, hCiH⟩
  refine ⟨⟨hQi ▸ hqi', hTl ▸ htl', hSndH, hCmpH⟩, fun nm ci ⟨s, hs, hu, hnm, hci, _⟩ => ?_⟩
  obtain ⟨nmS, ciS, hNmS, _, hCiS, _, hFindS⟩ := hSnd' s (hSlEq ▸ hs) hu
  have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hnm
  have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hci
  subst hEqN; subst hEqC; exact hFindS

private theorem kfdh_reflects_mono {H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hwf2 : LkHeapWf H2) (hle : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H2)
    (hSnd : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 s.name nm ∧ LiveCInfoIn H1 s.cinfo ci ∧ ci.name = nm)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) : LkEnvDataReflectsLkEnv H2 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm1, hci1, _⟩
  obtain ⟨nm0, ci0, hnm0, hci0, hcn0⟩ := hSnd s hs hu
  have hpos : 0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    have go : ∀ (xs : List LkEnvSlot), s ∈ xs →
        0 < bagOfEnvSlots xs s.name ∧ 0 < bagOfEnvSlots xs s.cinfo := by
      intro xs; induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h; rcases List.mem_cons.mp h with rfl | htl
        · unfold bagOfEnvSlots; rw [ite_eq_left hu]
          dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
        · obtain ⟨a, b⟩ := ih htl; unfold bagOfEnvSlots
          by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; dsimp only [bagAdd]; omega
          · rw [ite_eq_right hx]; exact ⟨a, b⟩
    exact go ed.slots hs
  have hnm0' := liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root hpos.1) hnm0
  have hci0' := liveCInfoIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root hpos.2) hci0
  rw [← liveNameIn_func hwf2 hnm0' hnm1, ← liveCInfoIn_func hwf2 hci0' hci1]
  exact hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩

private theorem kfdh_hmCells0_of_tz {rt envRaw stRaw : BitVec 64} {H_i : LkHeapMap}
    {ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
  obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
  unfold LkDecodeTcStateData.mem at hT0
  exact ⟨_, by have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩; fperm h2⟩

private theorem kfdh_split_ctx_ops_m2 {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mH_i m2 : Mem 64} (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap ≤ 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap ≤ 2 ^ 64)
    (hm2 : (region opsRaw oCap ⋆ region ctxRaw cCap ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m2) :
    ∃ c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 mRest2,
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest2) m2 ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
       td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mRest2 := by
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ :=
    sep_iff.mp (by fperm hm2b : (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩) : (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  obtain ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, hRest2⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩) :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆
       (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
        td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m2)
  exact ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2,
    sep_iff.mpr ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, rfl⟩, hRest2⟩

private theorem kfdh_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hsub : ∀ q, S1 q → S2 q) (h : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, h1, h2, h3⟩ := h
  exact ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ hp => hp.2,
    fun p hp => let ⟨o, ho, hm, he⟩ := h2 p hp.1
      ⟨o, ho, hm, fun q hq => (he q hq).imp_right fun hq' => hq'.imp_right fun hs =>
        ⟨hs, TwoZoneReach.step hp.2 hq⟩⟩,
    fun q hq => (h3 q (hsub q hq)).imp_right fun hq' => hq'.imp_right fun hs =>
      ⟨hs, TwoZoneReach.root hq⟩⟩

private theorem kfdh_free_co_preserve_liveCore
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {P_lk : LkEnv → Prop}
    {H2 : LkHeapMap} {ext2 : AllocMap} {ex2 hBag2 rest_i : Bag}
    {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 rc : BitVec 32}
    {mH2 m4 : Mem 64}
    (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE2 : ext2 ctxRaw = some cCap) (hOpsE2 : ext2 opsRaw = some oCap)
    (hEnv2 : v2AlignEnvInv (H2, ext2) envRaw ed2)
    (hTc2 : v2AlignTcInv (H2, ext2) stRaw envRaw td2)
    (hInv2 : v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))))
    (hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4)
    (hSnd4 : rc = 0#32 → ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      P_lk lkenv' ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) :
    lkCps c0MheapFreeSpec (rt, opsRaw, ())
      (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
        (fun _ m6 => rc = 0#32 → ∃ (lkenv' : LkEnv) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
          P_lk lkenv' ∧ (SfEnvLiveCore rt H6 envRaw lkenv' ⋆ F6) m6) m5) m4 := by
  have hmReg4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
       ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2)) m4 := by
    have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
    have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm h1)
    have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
    rw [show 40 + (cCap - 40) = cCap by omega] at h3
    have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
    rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
  have hSp2' : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mH2 := by
    intro q c hq
    rcases hSp2 q c hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · obtain ⟨mF4, _, _, _, hmF4, _⟩ := sep_iff.mp (by fperm hm4 :
        ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m4)
      have hqF4 : q ∈ mF4 := h8 mF4 hmF4
      obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF4
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF4
      rcases hqF4 with hqC | hqO
      · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg4 : (region ctxRaw cCap ⋆ _) m4)
        have hqInC : q ∈ mC := by
          have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
          rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hCtxE2 hq ⟨mC, hC, hqInC⟩).1))))
      · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg4 : (region opsRaw oCap ⋆ _) m4)
        have hqInO : q ∈ mO := by
          have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
          rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hOpsE2 hq ⟨mO, hO, hqInO⟩).1)))))
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; fperm hm4) fun m6 _ hEnv6 _ _ hm6 hrc0 => ?_
  obtain ⟨lkenv', H4, F4, hP, hCore4⟩ := hSnd4 hrc0
  have hLh4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  obtain ⟨⟨hQi', hTl', hSnd', hCmp'⟩, _⟩ := kfdh_slots_of_liveCore hEnv2 hLh4 (by fperm hm4) hCore4
  have hInv2E : v2HeapInv H2 (bagAdd ed2.bag (bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2
  have hm6' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ((ext2.erase opsRaw).erase ctxRaw) ⋆
      ed2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) envRaw ⋆
      (td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)) m6 := by
    rw [sep_emp] at hm6; fperm hm6
  obtain ⟨F6, hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    hEnv6 hInv2E hQi' hTl' hSnd' hCmp' hm6'
  exact ⟨lkenv', H2, F6, hP, hCore6⟩

/-! ## 2. Public Capstone: Live Kissat `lk_sf_v2_check_decl_hooks` (`sfV2CapstoneDeclOutSpec`) -/

public section

/-- **ZERO-`hStore`, ZERO-`hToCic`, ZERO-`hTc4`, ZERO-`hmE`, ZERO-`hHook` Live Kissat
`lk_sf_v2_check_decl_hooks` Capstone (`akf_checkDeclHooks_thm_liveKissat_sound`):**

Proves **`sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i`**
directly on `akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm
claimRet` for **ARBITRARY `BVP1` circuits `(progBytes fuelBytes : List UInt8) (pinWorkCap
stubRet : Nat)`**, arbitrary fresh `thmNm : LkName`, and arbitrary `claimRet : Nat` under
**REAL LIVE Kissat Mode-V hooks (`hooks = blk + 400#64 ≠ 0#64`)**.

Whenever `lk_sf_v2_check_decl_hooks` returns `rc = 0#32`:
1. **`claimRet = stubRet`** is forced,
2. **`claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`** (UNSAT soundness),
3. **`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False`** (SAT
   non-forgeability),
4. **`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧
   VEnvContainsDecl ∧ (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j`**! -/
theorem akf_checkDeclHooks_thm_liveKissat_sound
    {semL2 semL2P : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {pCb pExec nbTbl : BitVec 64}
    (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∀ {g as bs p xs m0 Q0 X0},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m0 Q0 (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m0 Q0 X0)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    {rt blk envRaw stRaw dP pins np rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H_i H_s : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {thmNm : LkName} {claimRet : Nat} {F_s : Mem 64 → Prop} {mH_i m_i : Mem 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hPinCache : (ed_i.qi &&& 0x100#32) = 0#32 ∨ UnivV2PinRoDecode.LkEnvPinsMatch lkenv mvM.pins)
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP ((akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      thmNm claimRet))) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp (bagAdd ed_i.bag rest_i)))
    (hBlk : kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
      (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hExEd : ∀ q, 0 < ed_i.bag q → 0 < ex_i q)
    (hTdVer : td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hCache : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
      lkenv H_i (lkDecodeTcToSfCaches td_i))
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        claimRet = stubRet ∧
        (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
        ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
        ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv)
          (H_j : LkHeapMap) (F_j : Mem 64 → Prop),
          lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet)) = some lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧
          VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧
          (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j)
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hConjDH : v2ObsEnvConj ΓpreDH :=
    v2PreDeclHooks_conj ro hΨAdM hΨAdA hM0 (v2Obs_envXFree_to_xMono hxb) hA0
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    kfdh_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    UnivV2LoopAlignPostLeavesNonInd.v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad
      v2DeclDepthNoMDataSpec_mono v2CheckStd3DeclSoundSpec_mono
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  obtain ⟨hMatch_i, hRef_i⟩ := kfdh_slots_of_liveCore hE hInv_i (by fperm hm) hCore
  obtain ⟨mTd_i, _, _, _, hmTd_i, _⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨hCsWf_i, _, hRcCs_i, _⟩ := sfSafeTcInv_to_sfTcCaches hT.1 hmTd_i
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := kfdh_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    kfdh_mpzClosed_anti (fun q hq => by subst hq; dsimp only [rcSupp, bagAdd]; omega) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))),
    (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet),
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap thmNm claimRet),
    td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hS3Rc _ _ hGate1 hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := hS3Rc.elim (fun h => absurd h hs3_0)
    (fun h => h.elim id (fun h => absurd h hs3_2))
  have hGate := hGate1 hs3_1
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRest1 : LkHeapLeOn (HeapReach H_i (rcSupp rest_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := kfMvBlkMem_mono hleH1 (fun _ _ _ h => h) (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hDecl1 : LiveDeclIn H1 dP ((akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap thmNm claimRet)) :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hMatch1 : qi_envMatches H1 ed_i lkenv := qi_envMatches_mono_on hleEd1 hMatch_i
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    kfdh_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hMatch_i.2.2.1 s hs hu
        ⟨nm, ci, hn, hc, hcn⟩) hRef_i
  have hPol := lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook (env := env) hGate hRef1
    (fun _ _ h => by cases h)
  have hT_v := akfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet
  have hHook : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) ((akfThmValV claimRet))) := by
    simpa [akfThmDecl, akfThm] using
      hPol ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet))
        ((akfThmValV claimRet))
  have hCache1 : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
    lkenv H1 (lkDecodeTcToSfCaches td_i) :=
    akf_cacheInv_mono_on (R_tot := td_i.bag)
      (fun q hq => by have := hRcCs_i q; omega) (fun q hq => by have := hRcCs_i q; omega)
      hCsWf_i hleTd1 hCache
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC => ?_
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, _, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw <;> simp [extC, AllocMap.erase, hq, hCtxNone]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]; rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  have hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0 := fun hCase hg => hAdRo hRoMatch hCase hg
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2Eq, hRest2⟩ :=
    kfdh_split_ctx_ops_m2 hc40 (Nat.le_of_lt hcFit) ho56 (Nat.le_of_lt hoFit) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    Eq mRest2, hRoMatch, by fperm hm2Eq, fun m3 hm3Eq => ?_⟩
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ he => he ▸ hRest2) (by fperm hm3Eq :
      ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRest2) m3)
    fperm t
  let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
    cCap oCap pes mvM rawOuter F_outer
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have hne1 : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    have h1 : extC q = some c := by dsimp only [extC]; rw [AllocMap.insert_ne _ hne1]; exact hq
    have hne2 : q ≠ opsRaw := fun he => by
      dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hne2]; exact h1
  have hBackCO : ∀ q c, q ∈ mH_i → extCO q = some c → ext_i q = some c := fun q c hqm hq => by
    have hNotIn : ∀ {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}, 0 < n →
        ((region p n ⋆ Eq mH_i) ⋆ R) m2 → q ≠ p := fun hn hsep heq => by
      subst heq
      obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hsep
      obtain ⟨mR, mH', _, hdR, hReg, hHeq⟩ := sep_iff.mp h12
      have h1 : q ∈ mR := (region_mem_iff hReg q).mpr ⟨0, hn, by simp⟩
      have h2 : q ∈ mH' := hHeq ▸ hqm
      have := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
      rw [← ExtHashMap.inter_eq, hdR] at this; exact ExtHashMap.not_mem_empty this
    have hneO : q ≠ opsRaw := hNotIn (n := oCap) (by omega)
      (R := LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap)
        ⋆ region ctxRaw cCap ⋆ ed_i.mem (H1, ext_i) envRaw
        ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw) (by fperm hm2)
    have hneC : q ≠ ctxRaw := hNotIn (n := cCap) (by omega)
      (R := LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap)
        ⋆ region opsRaw oCap ⋆ ed_i.mem (H1, ext_i) envRaw
        ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw) (by fperm hm2)
    dsimp only [extCO, extC] at hq
    rw [AllocMap.insert_ne _ hneO, AllocMap.insert_ne _ hneC] at hq; exact hq
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    have hco : ctxRaw ≠ opsRaw := fun h => by
      have h1 : extC opsRaw = some cCap := by rw [← h]; exact AllocMap.insert_self ext_i ctxRaw cCap
      dsimp only [extC] at h1; rw [hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hco]; exact AllocMap.insert_self ext_i ctxRaw cCap
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self extC opsRaw oCap
  have hEnvCO : v2AlignEnvInv (H1, extCO) envRaw ed_i :=
    ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1.1
      (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) fun q c _ h => hKeepCO q c h)
      hInv1.1.1, hEnv1.2⟩
  have hTcCO : v2AlignTcInv (H1, extCO) stRaw envRaw td_i :=
    ⟨sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1.1
      (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) fun q c _ h => hKeepCO q c h),
     hTc1.2⟩
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH_i ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    dsimp only [extCO] at hq; rw [AllocMap.insert_ne _ hqo] at hq
    by_cases hqc : q = ctxRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extC] at hq; rw [AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hT')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF' mH_i rfl)))))
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m3 := by
    have hE' := sep_mono (P := ed_i.mem (H1, ext_i) envRaw)
      (fun _ h => lkDecodeEnvData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hm3)
    have hT' := sep_mono (P := td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw)
      (fun _ h => lkDecodeTcStateData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hE')
    dsimp only [F_out]; fperm hT'
  have hRun3 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3 :=
    ⟨hrt, hCtxNe, hOpsNe, hOps48, hEnvCO, hTcCO, hInv1, mH_i,
     ⟨kfMvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBackCO hBlk1,
      hCtxE_CO, hOpsE_CO⟩, hSpCO, hm3'⟩
  have hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mHx : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB bagEmpty))) HA HB →
      (∀ q c, (q ∈ mHx ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mHx → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mHx → HookInv (HB, extB) hB mHx := by
    intro HA HB extA extB hB mHx hle hK hB' ⟨hM, hC, hO⟩
    exact ⟨kfMvBlkMem_mono (hle.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      (fun q c hq => hK q c (Or.inl hq)) hB' hM,
      hK ctxRaw cCap (Or.inr (Or.inl rfl)) hC, hK opsRaw oCap (Or.inr (Or.inr (Or.inl rfl))) hO⟩
  have hTc4Pin := kfSafe_ad4_align_pin (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw)
    (pAI := pAI) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl)
    (ev := ev) (csH := csH) (pes := pes) (mvM := mvM) (rawOuter := rawOuter) (F_outer := F_outer)
    api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad hnd hΨinM hΨtcM hΨLe hΨNb hCkM hDqM hB hBP hCb0 hc40 hcFit
    ho56 hoFit hCbBind hΨAd
  have hA : ∀ {HA HB : LkHeapMap} {edB rB : Bag},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edB rB))) HA HB →
      LkHeapLeOn (HeapReach HA (rcSupp rB)) HA HB := fun h =>
    h.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hTc4Safe : v2AdAlignTc4Safe Ψ_ad rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw
      pChk pES pIP pDE pAI HookInv bagEmpty F_out :=
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hRe hlp hRlp hR hC =>
      hTc4Pin.1 he hRe hlp hRlp hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hse hRse hoe hR hC =>
      hTc4Pin.2.1 hse hRse hoe hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty hRty hR hC =>
      hTc4Pin.2.2.1 hty hRty hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hRt hs hRs hR hC =>
      hTc4Pin.2.2.2 ht hRt hs hRs hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR'⟩
  have hSafeAd : ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (_, ()) m4 =>
        ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag) (ed2 : LkDecodeEnvData)
          (td2 : LkDecodeTcStateData) (le2 es2 : BitVec 32),
          LkHeapLeOn (HeapReach H1 (rcSupp rest_i)) H1 H2 ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            HookInv rest_i F_out H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m4)
      (fun _ _ _ _ => False) :=
    hAdSafePre _ m3 _ _
      (v2AddDeclNonInd_preserves_align (d := (akfThmDecl (encodeBytes progBytes) (encodeBytes
        fuelBytes) pinWorkCap thmNm claimRet)) hHookMono trivial
        (fun _ h => by simp [bagEmpty] at h) ⟨hne, hDecl1⟩ hrtD hTc4Safe
        (fun _ _ _ _ hEq => by cases hEq) hRun3)
  have hClEd1 : LkMpzAllocClosedOn H1 (rcSupp ed_i.bag) :=
    lkMpzAllocClosedOn_mono hleEd1
      (kfdh_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hCl)
  have hSoundAd := akf_addDecl_thm_liveKissat_noStore_sound api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad hnd hxb
    hL1 hΨAdM hΨAdA hM0 hA0 hΨinM hΨtcM hΨLe hΨNb hCkM hDqM hB hBP hFit hStub hTr hFresh hCb0
    hc40 hcFit ho56 hoFit hCbBind hΨAd hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hHook hExEd
    hClEd1 hTdVer hCache1 hMatch1 hDecl1 hrtD hRun3
  let P_lk (lkenv' : LkEnv) : Prop :=
    claimRet = stubRet ∧
    (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
    ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
    ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv),
      lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap thmNm claimRet)) = some lkenv' ∧
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
      EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap thmNm claimRet) ∧
      VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap thmNm claimRet)
  refine hAdM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConjDH hSafeAd hSoundAd)
    fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩, hSnd4⟩ => ?_
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2⟩, hSp2, hm4⟩
  refine lkCps_mono c0MheapFreeSpec_mono_d2
    (kfdh_free_co_preserve_liveCore (P_lk := P_lk) (rc := rc) hCtxNe hOpsNe hc40 hcFit ho56 hoFit
      hCtxE2 hOpsE2 hEnv2 hTc2 hInv2 hSp2 hm4 fun h0 => ?_)
    fun _ _ h5 => lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun _ _ h6 h0 => ?_
  · obtain ⟨hEqS, hU, hSatR, bS', b', e', lke', H4, F4, hAdd, a1, a2, a3, a4, a5, a6, hC4⟩ :=
      hSnd4 h0
    exact ⟨lke', H4, F4, ⟨hEqS, hU, hSatR, bS', b', e', hAdd, a1, a2, a3, a4, a5, a6⟩, hC4⟩
  · obtain ⟨lke', H6, F6, ⟨hEqS, hU, hSatR, bS', b', e', hAdd, a1, a2, a3, a4, a5, a6⟩, hC6⟩ :=
      h6 h0
    exact ⟨hEqS, hU, hSatR, bS', b', e', lke', H6, F6, hAdd, a1, a2, a3, a4, a5, a6, hC6⟩


/-- **Arbitrary-Circuit SAT Rejection Corollary (`akf_checkDeclHooks_sat_reject_sound`):**
for ANY satisfiable `BVP1` circuit (`∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat`) fitting
within `qbe3MaxBytes`, compiled `lk_sf_v2_check_decl_hooks` (`sfV2CapstoneDeclOutSpec`) under live
Kissat Mode-V hooks **PROVABLY REJECTS (`rc ≠ 0#32`)** `akfThmDecl ... thmNm 20`! -/
theorem akf_checkDeclHooks_sat_reject_sound
    {semL2 semL2P : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {pCb pExec nbTbl : BitVec 64}
    (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∀ {g as bs p xs m0 Q0 X0},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m0 Q0 (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m0 Q0 X0)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hSat : ∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    {rt blk envRaw stRaw dP pins np rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H_i H_s : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {thmNm : LkName} {F_s : Mem 64 → Prop} {mH_i m_i : Mem 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (hPinCache : (ed_i.qi &&& 0x100#32) = 0#32 ∨ UnivV2PinRoDecode.LkEnvPinsMatch lkenv mvM.pins)
    (hRecs : V2ArbKissatPinnedEnvRecsOk
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP
      (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm 20))
    (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp (bagAdd ed_i.bag rest_i)))
    (hBlk : kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
      (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hExEd : ∀ q, 0 < ed_i.bag q → 0 < ex_i q)
    (hTdVer : td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hCache : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      bud env oc lkenv H_i (lkDecodeTcToSfCaches td_i))
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) _ => rc ≠ 0#32)
      (fun _ _ _ _ => False) := by
  have hMain := akf_checkDeclHooks_thm_liveKissat_sound api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad hnd hxb
    hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hΨinM hΨtcM hΨLe hΨNb hCkM hDqM hB hBP hCb0
    hCbBind hAdRo hAdOps hFit hStub hTr hFresh hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hrt hne
    hld hrtD hE hT hI hCl hBlk hSp hExEd hTdVer hCache hCore hm
  exact UnivV2IndObsBase.v2Obs_foldFnEnv_postMono (ro := ro) (Ψ := Ψ_ad) hM0 _ _ _ _ _ _ _ _ _
    (fun ⟨rc, ⟨⟩⟩ _ h h0 => (h h0).2.2.1 hSat rfl) hMain

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp Arch-Free 3-Circuit Master + Anti-Vacuity Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Arch-Free
3-Circuit Master + Anti-Vacuity Witness (`akf_arbCircuitDeclHooks_archFree_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!):
1. Concrete Full-CIC `.thmDecl` (`akfThmDecl`) verification + consistency + UNSAT/SAT semantics
   across ALL THREE real circuits (`kissatXorSelfProgBytes` [`144` B], `kissatUnsatProgBytes`
   [`168` B], and SAT negative control `kissatSatProgBytes` [`104` B] proving `rc ≠ 20` and
   `¬ IsDefEqCastB ... (akfValTyV 20) (akfThmTypeV ... 20) Prop`),
2. Simultaneous constructive anti-vacuity inhabitation of ALL runtime preconditions of
   `akf_checkDeclHooks_thm_liveKissat_sound` on ALL THREE concrete `lkenvArbKissat` environments:
   `TrEnvCastB`, `EnvFreshAligned`, `lkSfEnvPassesPins`, `V2ArbKissatPinnedEnvRecsOk`, `KfEqEnvOk`,
   `AkfCacheInv` on empty `SfTcCaches`, `hPinCache` (`((0#32 : BitVec 32) &&& 0x100#32) = 0#32`),
   `RespectsStdHooks`, and `decodeLkmvBlob (mvKissatCicArb ...) = some (kwPinBlobArb ...)`! -/
theorem akf_arbCircuitDeclHooks_archFree_zero_hyp_witness :
    (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
     kissatXorSelfExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let env0 := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let d := akfThmDecl kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatXorSelfProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       lkenv0.addConst (.thmInfo (akfThm kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
     kissatUnsatExpr.Unsat ∧
     ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let env0 := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let d := akfThmDecl kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20
       lkenv0.addConst (.thmInfo (akfThm kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub bud : VBudget),
       let env0 := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let lkenv0 := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       rc ≠ (20 : UInt64) ∧
       TrEnvCastB (fun k => k ≤ 8) budSub bud env0 ocKissat10 lkenv0 ∧
       EnvFreshAligned lkenv0 env0 ∧
       lkSfEnvPassesPins lkenv0
         (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
         bud env0 ∧
       KfEqEnvOk bud lkenv0 ∧
       ¬ IsDefEqCastB (fun k => k ≤ 8) bud env0 ocKissat10 0 (fun _ => 0) []
         (akfValTyV 20) (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20)
         (.sort .zero)) ∧
    (∃ (rcX : UInt64) (bSX bX : VBudget) (csX : SfTcCaches),
      let lkeX := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
      let envX := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
      TrEnvCastB (fun k => k ≤ 8) bSX bX envX ocKissat10 lkeX ∧
      EnvFreshAligned lkeX envX ∧
      lkSfEnvPassesPins lkeX
        (kwPinSpecsArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat) ∧
      V2ArbKissatPinnedEnvRecsOk kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
        bX envX ∧
      KfEqEnvOk bX lkeX ∧
      AkfCacheInv kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
        bX envX ocKissat10 lkeX LkHeapMap.empty csX ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_xor_self_ok")) 0
        (akfThmTypeV kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat)
        (akfThmValV rcX.toNat)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat) =
        some (kwPinBlobArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat)) ∧
    (∃ (bSU bU : VBudget) (csU : SfTcCaches),
      let lkeU := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      let envU := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      TrEnvCastB (fun k => k ≤ 8) bSU bU envU ocKissat10 lkeU ∧
      EnvFreshAligned lkeU envU ∧
      lkSfEnvPassesPins lkeU (kwPinSpecsArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
      V2ArbKissatPinnedEnvRecsOk kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 bU envU ∧
      KfEqEnvOk bU lkeU ∧
      AkfCacheInv kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
        bU envU ocKissat10 lkeU LkHeapMap.empty csU ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_unsat_ok")) 0
        (akfThmTypeV kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) (akfThmValV 20)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
        some (kwPinBlobArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)) ∧
    (∃ (rcS : UInt64) (bSS bS : VBudget) (csS : SfTcCaches),
      let lkeS := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
      let envS := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
      rcS ≠ (20 : UInt64) ∧
      TrEnvCastB (fun k => k ≤ 8) bSS bS envS ocKissat10 lkeS ∧
      EnvFreshAligned lkeS envS ∧
      lkSfEnvPassesPins lkeS
        (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat) ∧
      V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
        bS envS ∧
      KfEqEnvOk bS lkeS ∧
      AkfCacheInv kissatSatProgNat kissatFuelNat kissatWorkCap8K
        bS envS ocKissat10 lkeS LkHeapMap.empty csS ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_sat_forged_ok")) 0
        (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20) (akfThmValV 20)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat) =
        some (kwPinBlobArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat)) := by
  let m0 : UnivTcCicEnvWpInv.SfMapState := ⟨0#64, 0#64, 0#64, [], 0⟩
  let p0 : UnivTcCicEnvWpInv.SfPsetState := ⟨0#64, 0#64, 0#64, [], 0⟩
  let cs0 : SfTcCaches := ⟨m0, m0, m0, m0, m0, p0, p0⟩
  have hCsEmpty : ∀ p f w bud env lkenv,
      AkfCacheInv p f w bud env ocKissat10 lkenv LkHeapMap.empty cs0 :=
    fun _ _ _ _ _ _ => akfCacheInv_of_empty rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  obtain ⟨hP1, hP2, hP3⟩ := akf_concrete_3circuits_pure_witness
  obtain ⟨_, _, rcX, _, _, _, _, hDecX, _, _, _, _, _, _, _⟩ := v2ArbKissat_xorSelf_0hyp
  obtain ⟨bSX, bX, _, hLeX, hTrX⟩ :=
    trEnvCastB_arbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
  obtain ⟨_, _, _, hDecU, _, _, _⟩ := v2ArbKissat_unsat_0hyp
  obtain ⟨bSU, bU, _, hLeU, hTrU⟩ :=
    trEnvCastB_arbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
  obtain ⟨_, _, rcS, _, _, _, hNeS, hDecS, _, _, _, _, _, _, _, _⟩ :=
    v2ArbKissat_sat_negControl_0hyp
  obtain ⟨bSS, bS, _, hLeS, hTrS⟩ :=
    trEnvCastB_arbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
  exact ⟨hP1, hP2, hP3,
    ⟨rcX, bSX, bX, cs0, hTrX,
      envFreshAligned_arbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat,
      lkenvArbKissat_passes_pins kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat,
      v2ArbKissatPinnedEnvRecsOk_arbKissat hLeX,
      akfEqEnvOk_arbKissat (fun c us h => hLeX.1 c us h),
      hCsEmpty _ _ _ _ _ _, by decide,
      akfThm_respectsStdHooks_str1 _ _ _ _ "kissat_xor_self_ok"
        (by decide) (by decide) (by decide) (by decide) (by decide),
      hDecX⟩,
    ⟨bSU, bU, cs0, hTrU,
      envFreshAligned_arbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20,
      lkenvArbKissat_passes_pins kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20,
      v2ArbKissatPinnedEnvRecsOk_arbKissat hLeU,
      akfEqEnvOk_arbKissat (fun c us h => hLeU.1 c us h),
      hCsEmpty _ _ _ _ _ _, by decide,
      akfThm_respectsStdHooks_str1 _ _ _ _ "kissat_unsat_ok"
        (by decide) (by decide) (by decide) (by decide) (by decide),
      hDecU⟩,
    ⟨rcS, bSS, bS, cs0, hNeS, hTrS,
      envFreshAligned_arbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat,
      lkenvArbKissat_passes_pins kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat,
      v2ArbKissatPinnedEnvRecsOk_arbKissat hLeS,
      akfEqEnvOk_arbKissat (fun c us h => hLeS.1 c us h),
      hCsEmpty _ _ _ _ _ _, by decide,
      akfThm_respectsStdHooks_str1 _ _ _ _ "kissat_sat_forged_ok"
        (by decide) (by decide) (by decide) (by decide) (by decide),
      hDecS⟩⟩

end

-- Compile-time `MetaM` zero-hyp (`isForall = false` raw & `Meta.whnf`) + non-triviality guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``akf_arbCircuitDeclHooks_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "akf_arbCircuitDeclHooks_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isConstOf ``True || w.isConstOf ``False then
      throwError "akf_arbCircuitDeclHooks_archFree_zero_hyp_witness has trivial conjunct: {w}"
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0)
      checkConj (w.getArg! 1)
  checkConj wh
  Lean.logInfo "UnivV2ArbCircuitDeclHooks OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 akf_checkDeclHooks_thm_liveKissat_sound
#assert_std3 akf_checkDeclHooks_sat_reject_sound
#assert_std3 akf_arbCircuitDeclHooks_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooks
