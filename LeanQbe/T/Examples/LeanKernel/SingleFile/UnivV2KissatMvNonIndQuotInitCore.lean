/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Unconditional `quotInit = false` `.quotDecl` Soundness on Aligned Two-Zone State
(`SingleFile/UnivV2KissatMvNonIndQuotInit`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Closes the `quotInit = false` first-time `.quotDecl` initialization branch directly on the
concrete aligned two-zone state (`LkTwoZoneExtInv rt H LkPersistMap.empty ext` + `v2HeapInv` +
`v2AlignEnvInv` + `v2EnvExtSplit` + `SfDeclLoopInvCastB`) for **ARBITRARY `ext : AllocMap`**
(superseding the legacy `sfEnvAddQuot0Spec` whose inner `lkQuotMk*Spec` OOM branches hardcoded
`lkDecCoreSpec` / `ext = AllocMap.empty`, with **ZERO `hQuotInitFalse`** and **ZERO
`¬ MultiMayOom`** assumptions!):

1. **`sfV2Align_envAddQuot_sound_initFalse` & `sfV2Align_envAddQuot_sound_uncond`:**
   executes REAL compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` across BOTH
   `quotInit = false` (full `lean__check_eq_type` + 4 freshness checks + exact `Quot`/`Quot.mk`/
   `Quot.lift`/`Quot.ind` AST construction + 4 `lk_env_add_const` installations +
   `lk_env_mark_quot_init` + clean-bit update + full OOM/error rollback) AND `quotInit = true`
   (idempotent), proving `rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧ ...`!
2. **`sfV2Align_addDecl_quot_sound_uncond`:**
   discharges real compiled `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on
   `decl = .quotDecl` (`declPtr = 9#64`) for BOTH `quotInit = false` AND `quotInit = true`,
   delivering `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `env.LE`, `LkEnvContainsDecl`,
   `VEnvContainsDecl`, `LkHeapLeOn`, `SfScratchOwned`, `SfLiveEnvCore`, AND `Q3`!
3. **`sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp` &
   `sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp_std3`:**
   eliminates `hQuotInitFalse` completely from MR 195's `sfV2Plain_hAdSound_nonInd_discharged`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Spec
open Env.Environment Env.ProofsEnv Env.ProofsDecl Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps
  lkExpectedEqType lkExpectedEqReflType lkQuotType lkQuotMkType lkQuotLiftType lkQuotIndType
  lkQuotVal lkQuotMkVal lkQuotLiftVal lkQuotIndVal lkQuotCheckEqTypePure lkEnvAddQuotPure)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpCore (t1 t2 t3)
open Kernel KernelV2 Wp Wp2
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec sfCanonΓL1_has_quot_err_of_env_rc)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivAddDeclCoreWpTable (lkEnvFindSlot_ne_none_of_probeWf lkEnvRehashFold_props
  lkEnvFindInsertSlot_set_props)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpClean (sfEnvIsEntryCleanLiveRoSpec sfCanonΓL1_has_env_is_entry_clean_liveRo)
open UnivArenaSnapWpZone (sfOpsLkHeapDenFramedZone)
open UnivArenaSnapWpZoneOps (sfEnvAddConst0Spec)
open UnivProofGateCoreSafeBase (sfCanonΓL1_has_expr_eqv_heap_safe)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init sfCanonΓL1_has_env_mark_quot_init
  sfCanonΓL1_has_cinfo_is_induct sfCanonΓL1_has_cinfo_val sfCanonΓL1_has_induct_val_ctors
  sfCanonΓL1_has_list_length)
open UnivLeafQuotSafeBuild (lkQuotBytes LkQuotNameSpecOk)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvFindSlot_some_props)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelSoundBase UnivV2AccelSoundTop
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll
  v2ObsEnvConj)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_preDeclHooks_has_all5)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_inc v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2EnvExtSplit_of_add v2EnvExtSplit_to_extFramed
  v2EnvEraseSpec v2LevelMkParamSpec v2ListConsSpec)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1
open UnivV2LoopAlignPostLeavesQuotCheck
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundPlainAddDecl
open UnivV2QuotAndNonIndSoundPlain
open UnivV2KissatMvNonIndQuotBuild UnivV2KissatMvNonIndQuotCheck
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndQuotInitCore leaked arch imports: {arch.toList}"

private def qi_decListCps (rt : BitVec 64) : List (BitVec 64) → Post [] → Mem 64 → Prop
  | [], Q, m => Q () m
  | o :: os, Q, m => lkCps lkDecExtCoreSpec (rt, o, ())
      (fun _ m1 => qi_decListCps rt os Q m1) m

private def qi_rbUnwindCps (rt pool env n2 n1 n0 : BitVec 64) (os : List (BitVec 64))
    (Q : Post []) (m : Mem 64) : Prop :=
  lkCps qi_envEraseOptSpec (rt, pool, env, n2, ()) (fun _ =>
  lkCps qi_envEraseOptSpec (rt, pool, env, n1, ()) (fun _ =>
  lkCps qi_envEraseOptSpec (rt, pool, env, n0, ()) (fun _ =>
    qi_decListCps rt os Q))) m

private def qi_leanEnvAddQuotCpsSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      qi_decListCps rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop := qi_rbUnwindCps rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps lkSfEnvIsQuotInitSpec (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else lkExpVoidCps qi_checkEqTypeSpec (rt, pool, env, ()) errQ
    (lkExpValCps qi_quotMkNameExpSpec (rt, 1#64, 0x00040004746F7551#64, ())
      errQ fun nmQ =>
    lkExpValCps qi_quotMkNameExpSpec (rt, nmQ, 0x0002000200006B6D#64, ())
      (decErr [nmQ]) fun nmMk =>
    lkExpValCps qi_quotMkNameExpSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    lkExpValCps qi_quotMkNameExpSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    lkExpVoidCps qi_quotCheckFreshSpec (rt, pool, env, nmQ, ()) (decErr nms4)
    (lkExpVoidCps qi_quotCheckFreshSpec (rt, pool, env, nmMk, ()) (decErr nms4)
    (lkExpVoidCps qi_quotCheckFreshSpec (rt, pool, env, nmL, ()) (decErr nms4)
    (lkExpVoidCps qi_quotCheckFreshSpec (rt, pool, env, nmI, ()) (decErr nms4)
    (lkExpValCps qi_quotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    lkExpValCps qi_quotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps qi_quotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps v2LevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps v2LevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps (v2ListConsSpec LiveNameIn) (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps v2QuotMkLpsUvSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps v2QuotMkTypeExactSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ())
      (decErr pre11) fun ciQ =>
    lkCps v2QuotMkMkTypeExactSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps v2QuotMkLiftTypeExactSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps v2QuotMkIndTypeExactSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps qi_quotAddConstSpec (rt, pool, env, ciQ, ())
      (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, env, ciMk, ())
      (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, env, ciL, ())
      (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, env, ciI, ())
      (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      lkCps sfEnvIsEntryCleanLiveRoSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := qi_rbUnwindCps rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps qi_envMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

private theorem qi_decM : SpecMono lkDecExtCoreSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h hi
private theorem qi_erM : SpecMono qi_envEraseOptSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [qi_envEraseOptSpec] at h ⊢
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, R, nmV, d, F, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨H, ext, R, nmV, d, F, h1, h2, h3, h4, h5, h6, h7,
      fun rc H' d' m' a b c d1 e f g h' => hi _ _ (h8 rc H' d' m' a b c d1 e f g h')⟩
private theorem qi_isQM : SpecMono lkSfEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfEnvIsQuotInitSpec] at h ⊢
  by_cases h0 : env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨q, R, hm, hq⟩; exact ⟨q, R, hm, hi _ _ hq⟩
private theorem qi_chkM : SpecMono qi_checkEqTypeSpec := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [qi_checkEqTypeSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, rest, d, lk, F, h1, h2, h3, h4, h5, h6⟩
    exact ⟨H, ext, rest, d, lk, F, h1, h2, h3, h4, h5,
      fun a b c d1 e f g h' i j hm' => hi _ _ (h6 a b c d1 e f g h' i j hm')⟩
private theorem qi_mkNmM : SpecMono qi_quotMkNameExpSpec := by
  rintro ⟨rt, pre, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, vp, F, h1, h2, h3, h4, h5, h6, h7⟩ hi
  exact ⟨H, ext, R, vp, F, h1, h2, h3, h4, h5, h6,
    fun a b c d e f g h' i hm' => hi _ _ (h7 a b c d e f g h' i hm')⟩
private theorem qi_freshM : SpecMono qi_quotCheckFreshSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, d, lk, F, h1, h2, h3, h4, h5, h6,
    h7⟩ hi
  exact ⟨H, ext, R, nv, d, lk, F, h1, h2, h3, h4, h5, h6, fun a b c d1 => hi _ _ (h7 a b c d1)⟩
private theorem qi_paramM : SpecMono v2LevelMkParamSpec := by
  rintro ⟨rt, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, F, h1, h2, h3, h4, h5⟩ hi
  exact ⟨H, ext, R, nv, F, h1, h2, h3, h4, fun a b c d e f g => hi _ _ (h5 a b c d e f g)⟩
private theorem qi_consM : SpecMono (v2ListConsSpec LiveNameIn) := by
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, a, as, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, a, as, F, h1, h2, h3, h4, h5, fun r H' m' a' b' c' d' => hi _ _
    (h6 r H' m' a' b' c' d')⟩
private theorem qi_lpsUvM : SpecMono v2QuotMkLpsUvSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, vu, vv, F, h1, h2, h3, h4, h5, h6, h7, h8⟩ hi
  exact ⟨H, ext, R, vu, vv, F, h1, h2, h3, h4, h5, h6, h7, fun r H' m' a b c d => hi _ _
    (h8 r H' m' a b c d)⟩
private theorem qi_mkTyM : SpecMono v2QuotMkTypeExactSpec := by
  rintro ⟨rt, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, F, h1, h2, h3, h4, h5, fun r H' m' a b c d => hi _ _ (h6 r H' m' a b c d)⟩
private theorem qi_mkMkM : SpecMono v2QuotMkMkTypeExactSpec := by
  rintro ⟨rt, nm, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7, h8⟩ hi
  exact ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7,
    fun r H' m' a b c d => hi _ _ (h8 r H' m' a b c d)⟩
private theorem qi_mkLfM : SpecMono v2QuotMkLiftTypeExactSpec := by
  rintro ⟨rt, ne, nq, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hi
  exact ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun r H' m' a b c d => hi _ _ (h12 r H' m' a b c d)⟩
private theorem qi_mkInM : SpecMono v2QuotMkIndTypeExactSpec := by
  rintro ⟨rt, nq, nm, u, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hi
  exact ⟨H, ext, R, F, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun r H' m' a b c d => hi _ _ (h10 r H' m' a b c d)⟩
private theorem qi_mkCiM : SpecMono qi_quotMkCinfoExpSpec := by
  rintro ⟨rt, nm, lps, ty, k, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, lv, tyE, F, h1, h2, h3, h4, h5, h6,
    h7, h8, h9⟩ hi
  exact ⟨H, ext, R, nv, lv, tyE, F, h1, h2, h3, h4, h5, h6, h7, h8,
    fun a b c d e f g h' i hm' => hi _ _ (h9 a b c d e f g h' i hm')⟩
private theorem qi_addCM : SpecMono qi_quotAddConstSpec := by
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, qv, d, lk, F, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10⟩ hi
  exact ⟨H, ext, R, qv, d, lk, F, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun a b c d1 e f g h' i j k l n o hm' => hi _ _ (h10 a b c d1 e f g h' i j k l n o hm')⟩
private theorem qi_isClM : SpecMono sfEnvIsEntryCleanLiveRoSpec := by
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, qn, es, cap, len, tomb, ver, up, qi, tl, sl, h1,
    h2, h3, h4⟩ hi
  exact ⟨rt, H, qn, es, cap, len, tomb, ver, up, qi, tl, sl, h1, h2, h3, fun r => hi _ _ (h4 r)⟩
private theorem qi_mkC4M : SpecMono qi_envMarkQuotClean4Spec := by
  rintro ⟨pool, env, q, mk, l, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, ext, R, d, lk, n1, n2, n3, n4, F, h1, h2,
    h3, h4, h5, h6, h7, h8, h9⟩ hi
  exact ⟨rt, H, ext, R, d, lk, n1, n2, n3, n4, F, h1, h2, h3, h4, h5, h6, h7, h8,
    fun d' m' a b c d1 hm' => hi _ _ (h9 d' m' a b c d1 hm')⟩

local macro "qi_step" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))
local macro "qi_bind" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "qi_unwind" hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [qi_decListCps] at $h:ident
             repeat (qi_step $hDec qi_decM $h)
             sym => fsteps))
local macro "qi_rb_unwind" hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [qi_rbUnwindCps] at $h:ident
             qi_step $hEr qi_erM $h
             qi_step $hEr qi_erM $h
             qi_step $hEr qi_erM $h
             qi_unwind $hDec $h))
local macro "qi_try_val" hFn:ident hM:term:max hDec:ident h:ident v:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qi_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qi_try_void" hFn:ident hM:term:max hDec:ident h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qi_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qi_try_rb" hFn:ident hM:term:max hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => qi_rb_unwind $hEr $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qi_chk_eq" v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v = $c
             · rw [ite_eq_left hc_] at $h:ident; subst hc_
               sym => fsteps; ftactic => qi_unwind $hDec $h
             rw [ite_eq_right hc_] at $h:ident))

private theorem qi_lean_env_add_quot_cps_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hParam : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" sfEnvIsEntryCleanLiveRoSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" qi_envMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" qi_envEraseOptSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" v2QuotMkLpsUvSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" v2QuotMkTypeExactSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" v2QuotMkMkTypeExactSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" v2QuotMkLiftTypeExactSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" v2QuotMkIndTypeExactSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" qi_quotCheckFreshSpec)
    (hAddE : Γ.Has "lean__quot_add_const" qi_quotAddConstSpec)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" qi_quotMkNameExpSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" qi_quotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type" qi_checkEqTypeSpec) :
    ∀ xs m Q X, qi_leanEnvAddQuotCpsSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [qi_leanEnvAddQuotCpsSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  qi_bind hIsQ qi_isQM h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine Env.QuotProofs.wp_call_m hChk qi_chkM h ?_; clear h
  rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine Env.QuotProofs.wp_call_m hMkNmE qi_mkNmM h ?_; clear h
  rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmMk; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmL; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmI; sym => fsteps; ftactic =>
  qi_try_void hFresh qi_freshM hDec h; sym => fsteps; ftactic =>
  qi_try_void hFresh qi_freshM hDec h; sym => fsteps; ftactic =>
  qi_try_void hFresh qi_freshM hDec h; sym => fsteps; ftactic =>
  qi_try_void hFresh qi_freshM hDec h; clear hFresh; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmEq; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmU; sym => fsteps; ftactic =>
  qi_try_val hMkNmE qi_mkNmM hDec h nmV; clear hMkNmE
  sym => fsteps; ftactic =>
  qi_step hInc Env.QuotProofs.lkIncSpec_mono h; qi_bind hParam qi_paramM h lvlU
  qi_chk_eq lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  qi_step hInc Env.QuotProofs.lkIncSpec_mono h; qi_bind hParam qi_paramM h lvlV
  qi_chk_eq lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  qi_step hInc Env.QuotProofs.lkIncSpec_mono h; qi_bind hCons qi_consM h lpsU
  qi_chk_eq lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  qi_bind hLpsUV qi_lpsUvM h lpsUV
  qi_chk_eq lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  qi_step hMkTy qi_mkTyM h
  qi_try_val hMkCiE qi_mkCiM hDec h ciQ; sym => fsteps; ftactic =>
  qi_step hMkMk qi_mkMkM h
  qi_try_val hMkCiE qi_mkCiM hDec h ciMk; sym => fsteps; ftactic =>
  qi_step hMkLift qi_mkLfM h
  qi_try_val hMkCiE qi_mkCiM hDec h ciL; sym => fsteps; ftactic =>
  qi_step hMkInd qi_mkInM h
  qi_try_val hMkCiE qi_mkCiM hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  qi_try_rb hAddE qi_addCM hErase hDec h; sym => fsteps; ftactic =>
  qi_try_rb hAddE qi_addCM hErase hDec h; sym => fsteps; ftactic =>
  qi_try_rb hAddE qi_addCM hErase hDec h; sym => fsteps; ftactic =>
  qi_try_rb hAddE qi_addCM hErase hDec h; sym => fsteps; ftactic =>
  qi_step hMarkQ Env.QuotProofs.lkEnvMarkQuotInitSpec_mono h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    qi_bind hIsClean qi_isClM h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        qi_step hMkQ4 qi_mkC4M h
        apply hJc; qi_rb_unwind hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => qi_rb_unwind hErase hDec h

private theorem qi_has_lean_env_add_quot_cps (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__env_add_quot" qi_leanEnvAddQuotCpsSpec := by
  have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_cons, lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_list_cons" || f.name == "lk_level_mk_param") rfl
  have hCore :
      List.Sublist [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hEnv : List.Sublist [lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_env_mark_quot_init" ||
      f.name == "lk_env_is_quot_init" || f.name == "lk_env_erase") rfl
  have hSc : List.Sublist [lk_env_is_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_is_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hQ1 : List.Sublist [lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type,
      lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const,
      lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type,
      lean__env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_quot_mk_lps_uv" ||
      f.name == "lk_quot_mk_type" || f.name == "lk_quot_mk_mk_type" ||
      f.name == "lk_quot_mk_lift_type" || f.name == "lk_quot_mk_ind_type" ||
      f.name == "lean__quot_check_fresh" || f.name == "lean__quot_add_const" ||
      f.name == "lean__quot_mk_name_exp" || f.name == "lean__quot_mk_cinfo_exp" ||
      f.name == "lean__check_eq_type" || f.name == "lean__env_add_quot") rfl
  have hSub1 : List.Sublist ([lk_inc, lk_dec, lk_list_cons, lk_level_mk_param,
    lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase,
      lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv, lk_quot_mk_type,
      lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh,
      lean__quot_add_const, lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type] ++
      [lean__env_add_quot]) lkSfRtCoreEnv_fns := by
    have h :=
      lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) hEnv (List.nil_sublist _) hSc hQ1
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase,
      lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv, lk_quot_mk_type,
      lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh,
      lean__quot_add_const, lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type])
    (f := lean__env_add_quot) hSub1 (by t_kernel_rfl)
    (lkQuot_fns_wf lean__env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      qi_lean_env_add_quot_cps_wp _ (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_dec_extCore ro)
        (sfCanonΓL1_has_v2_list_cons (ElemReal := LiveNameIn) (fun hle h =>
          liveNameIn_mono hle h) ro)
        (sfCanonΓL1_has_v2_level_mk_param ro hnd) (sfCanonΓL1_has_env_is_quot_init ro hnd)
        (sfCanonΓL1_has_env_mark_quot_init ro hnd)
        (sfCanonΓL1_has_env_is_entry_clean_liveRo ro hnd)
        (qi_has_env_mark_quot_clean4 ro hnd) (qi_has_env_erase_opt ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_lps_uv ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_type_exact ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_mk_type_exact ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_lift_type_exact ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_ind_type_exact ro hnd) (qi_has_quot_check_fresh ro hnd)
        (qi_has_quot_add_const ro hnd) (qi_has_quot_mk_name_exp ro hnd)
        (qi_has_quot_mk_cinfo_exp ro hnd) (qi_has_check_eq_type ro hnd) xs m Q _ hs)

private def qi_St (rt envRaw : BitVec 64) (H0 : LkHeapMap) (ext0 : AllocMap) (es0 : BitVec 64)
    (rest : Bag) (F : Mem 64 → Prop) (ls : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
    (d : LkDecodeEnvData) (m : Mem 64) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H ∧
  (∀ q c, (∀ mF, F mF → q ∈ mF) → ext0 q = some c → ext q = some c) ∧
  (∀ q c, ext q = some c →
    (d.es ≠ 0#64 ∧ q = d.es) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c)) ∧
  v2EnvExtSplit ext envRaw d F ∧
  v2AlignEnvInv (H, ext) envRaw d ∧
  v2HeapInv H (UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m

private theorem qi_extNew_refl (ext : AllocMap) (es : BitVec 64) :
    ∀ q c, ext q = some c → (es ≠ 0#64 ∧ q = es) ∨ ((es ≠ 0#64 → q ≠ es) ∧ ext q = some c) :=
  fun q _ hq => by
    by_cases h : es ≠ 0#64 ∧ q = es
    · exact Or.inl h
    · exact Or.inr ⟨fun hne heq => h ⟨hne, heq⟩, hq⟩

private theorem qi_extNew_trans {ext0 ext1 ext2 : AllocMap} {es0 es1 es2 : BitVec 64}
    (h01 : ∀ q c, ext1 q = some c →
      (es1 ≠ 0#64 ∧ q = es1) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c))
    (h12 : ∀ q c, ext2 q = some c →
      (es2 ≠ 0#64 ∧ q = es2) ∨ ((es1 ≠ 0#64 → q ≠ es1) ∧ ext1 q = some c)) :
    ∀ q c, ext2 q = some c →
      (es2 ≠ 0#64 ∧ q = es2) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c) :=
  fun q c hq => by
    rcases h12 q c hq with h2 | ⟨hne1, h1⟩
    · exact Or.inl h2
    · rcases h01 q c h1 with ⟨h1ne, rfl⟩ | h0
      · exact absurd rfl (hne1 h1ne)
      · exact Or.inr h0

private theorem qi_mem_reach_rcAddList {H : LkHeapMap} {R : Bag} {ls : List (BitVec 64)}
    {x : BitVec 64} (hx : x ∈ ls) :
    HeapReach H (rcSupp (UnivAlgExprWpBase.rcAddList R ls)) x := by
  induction ls with
  | nil => cases hx
  | cons y ys ih =>
    rw [UnivAlgExprWpBase.rcAddList_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)
    · exact q4_reach_mono_rcAdd1 (ih htl)

private theorem qi_decList_err {rt envRaw : BitVec 64} {H0 : LkHeapMap} {ext0 : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {F : Mem 64 → Prop} {Q : Post []}
    (hDone : ∀ H ext d m, qi_St rt envRaw H0 ext0 es0 rest F [] H ext d m → Q () m) :
    ∀ (ls : List (BitVec 64)) {H ext d m},
      qi_St rt envRaw H0 ext0 es0 rest F ls H ext d m → qi_decListCps rt ls Q m
  | [], _, _, _, _, h => hDone _ _ _ _ h
  | o :: os, H, ext, d, m, ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩ => by
    dsimp only [qi_decListCps, lkCps]
    rw [UnivAlgExprWpBase.rcAddList_cons] at hInv
    refine v2HeapInv_dec (v2EnvExtSplit_to_extFramed hSp) hInv (by fperm hm)
      fun _ H1 m1 hle1 _ hInv1 hm1 => ?_
    have hle1B : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d.bag rest))) H H1 :=
      hle1.anti fun _ hr => q4_reach_mono_rcAddList hr
    have hEnv1 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv1.1.1 (hle1B.anti fun _ hr =>
      q4_reach_mono_addL hr)
    exact qi_decList_err hDone os
      ⟨lkHeapLeOn_reach_trans hle0 (hle1B.anti fun _ hr => q4_reach_mono_add hr),
       hF0, hN0, hSp, hEnv1, hInv1, q4_tz_envMem_swap hm1⟩

private theorem qi_decList_ok {rt envRaw : BitVec 64} {H0 : LkHeapMap} {ext0 : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {F : Mem 64 → Prop} {lkenv' : LkEnv} {Q : Post []}
    (hDone : ∀ H ext d m, qi_St rt envRaw H0 ext0 es0 rest F [] H ext d m →
      qi_envMatches H d lkenv' → Q () m) :
    ∀ (ls : List (BitVec 64)) {H ext d m},
      qi_St rt envRaw H0 ext0 es0 rest F ls H ext d m → qi_envMatches H d lkenv' →
      qi_decListCps rt ls Q m
  | [], _, _, _, _, h, hm => hDone _ _ _ _ h hm
  | o :: os, H, ext, d, m, ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩, hMatch => by
    dsimp only [qi_decListCps, lkCps]
    rw [UnivAlgExprWpBase.rcAddList_cons] at hInv
    refine v2HeapInv_dec (v2EnvExtSplit_to_extFramed hSp) hInv (by fperm hm)
      fun _ H1 m1 hle1 _ hInv1 hm1 => ?_
    have hle1B : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d.bag rest))) H H1 :=
      hle1.anti fun _ hr => q4_reach_mono_rcAddList hr
    have hEnv1 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv1.1.1 (hle1B.anti fun _ hr =>
      q4_reach_mono_addL hr)
    have hMatch1 := qi_envMatches_mono_on (hle1B.anti fun _ hr => q4_reach_mono_addL hr) hMatch
    exact qi_decList_ok hDone os
      ⟨lkHeapLeOn_reach_trans hle0 (hle1B.anti fun _ hr => q4_reach_mono_add hr),
       hF0, hN0, hSp, hEnv1, hInv1, q4_tz_envMem_swap hm1⟩ hMatch1

private theorem qi_erase_cps {rt pool envRaw nm : BitVec 64} {H0 H : LkHeapMap}
    {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hSt : qi_St rt envRaw H0 ext0 es0 rest F ls H ext d m)
    (hnm : nm = 0#64 ∨ ∃ nmV : LkName, LiveNameIn H nm nmV ∧ nm ∈ ls)
    (hK : ∀ rc H' d' m', LkHeapLeOn (HeapReach H (rcSupp
      (UnivAlgExprWpBase.rcAddList rest ls))) H H' →
      qi_St rt envRaw H0 ext0 es0 rest F ls H' ext d' m' → Q (rc, ()) m') :
    lkCps qi_envEraseOptSpec (rt, pool, envRaw, nm, ()) Q m := by
  rcases hSt with ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩
  dsimp only [lkCps, qi_envEraseOptSpec]
  rcases hnm with rfl | ⟨nmV, hnmV, hmem⟩
  · rw [ite_eq_left rfl]
    exact hK 0#32 H d m (LkHeapLeOn.refl _ H) ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩
  · have hnmNe : nm ≠ 0#64 := by
      cases nmV with
      | anonymous => rw [hnmV]; decide
      | str _ _ | num _ _ => rcases hnmV with ⟨_, _, hc, _⟩; exact hc.1
    rw [ite_eq_right hnmNe]
    have hInvB : v2HeapInv H (bagAdd d.bag (UnivAlgExprWpBase.rcAddList rest ls)) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv
    refine ⟨H, ext, UnivAlgExprWpBase.rcAddList rest ls, nmV, d, F, hEnv.1, hEnv.2, hnmV,
      qi_mem_reach_rcAddList hmem, hInvB, v2EnvExtSplit_to_extFramed hSp, hm,
      fun rc H' d' m' hle _ hesEq hE1 hE2 hInv' _ hm' => ?_⟩
    have hInv'' : v2HeapInv H' (UnivAlgExprWpBase.rcAddList (bagAdd d'.bag rest) ls) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv'
    have hSp' : v2EnvExtSplit ext envRaw d' F := fun q c hq => by
      rcases hSp q c hq with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hesEq ▸ h2))
      · exact Or.inr (Or.inr h3)
    exact hK rc H' d' m' hle ⟨lkHeapLeOn_reach_trans hle0
      (hle.anti fun _ hr => q4_reach_mono_rcAddList hr),
      hF0, hesEq ▸ hN0, hSp', ⟨hE1, hE2⟩, hInv'', hm'⟩

private theorem qi_rbUnwind_err {rt pool envRaw n2 n1 n0 : BitVec 64} {H0 H : LkHeapMap}
    {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m : Mem 64} {Q : Post []}
    (hSt : qi_St rt envRaw H0 ext0 es0 rest F ls H ext d m)
    (h2 : n2 = 0#64 ∨ ∃ v, LiveNameIn H n2 v ∧ n2 ∈ ls)
    (h1 : n1 = 0#64 ∨ ∃ v, LiveNameIn H n1 v ∧ n1 ∈ ls)
    (h0 : n0 = 0#64 ∨ ∃ v, LiveNameIn H n0 v ∧ n0 ∈ ls)
    (hDone : ∀ H' ext' d' m', qi_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q () m') :
    qi_rbUnwindCps rt pool envRaw n2 n1 n0 ls Q m := by
  dsimp only [qi_rbUnwindCps]
  refine qi_erase_cps hSt h2 fun _ H1 d1 m1 hle1 hSt1 => ?_
  have h1' : n1 = 0#64 ∨ ∃ v, LiveNameIn H1 n1 v ∧ n1 ∈ ls :=
    h1.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle1 (heapClosed_reach _ _)
      (qi_mem_reach_rcAddList hm) hv, hm⟩
  have h0' : n0 = 0#64 ∨ ∃ v, LiveNameIn H1 n0 v ∧ n0 ∈ ls :=
    h0.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle1 (heapClosed_reach _ _)
      (qi_mem_reach_rcAddList hm) hv, hm⟩
  refine qi_erase_cps hSt1 h1' fun _ H2 d2 m2 hle2 hSt2 => ?_
  have h0'' : n0 = 0#64 ∨ ∃ v, LiveNameIn H2 n0 v ∧ n0 ∈ ls :=
    h0'.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle2 (heapClosed_reach _ _)
      (qi_mem_reach_rcAddList hm) hv, hm⟩
  exact qi_erase_cps hSt2 h0'' fun _ H3 d3 m3 _ hSt3 => qi_decList_err hDone ls hSt3

private theorem qi_step_mkCinfo {rt envRaw nm lps ty : BitVec 64} {kind : BitVec 32}
    {vNm : LkName} {vLps : List LkName} {tyE : LkExpr} {H0 H2 : LkHeapMap} {ext0 ext : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m2 : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hle1 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H2)
    (hF0 : ∀ q c, (∀ mF, F mF → q ∈ mF) → ext0 q = some c → ext q = some c)
    (hN0 : ∀ q c, ext q = some c →
      (d.es ≠ 0#64 ∧ q = d.es) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c))
    (hSp : v2EnvExtSplit ext envRaw d F) (hEnv2 : v2AlignEnvInv (H2, ext) envRaw d)
    (hInv2 : v2HeapInv H2 (v2OptAdd (UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls) ty))
    (hm2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ d.mem (H2, ext) envRaw ⋆ F) m2)
    (hNm : LiveNameIn H2 nm vNm) (hNmMem : nm ∈ ls)
    (hLps : LiveLpsIn H2 lps vLps) (hLpsMem : lps ∈ ls) (hty : v2OptExprEq H2 ty tyE)
    (herr : ∀ err H3 m3, err ≠ 0#32 → qi_St rt envRaw H0 ext0 es0 rest F ls H3 ext d m3 →
      onErr err m3)
    (hok : ∀ ci H3 m3,
      LkHeapLeOn (HeapReach H2 (rcSupp (UnivAlgExprWpBase.rcAddList
        (bagAdd d.bag rest) ls))) H2 H3 →
      LiveCInfoIn H3 ci (.quotInfo ⟨⟨vNm, vLps, tyE⟩, v2QuotKindOfU32 kind⟩) →
      qi_St rt envRaw H0 ext0 es0 rest F (ci :: ls) H3 ext d m3 → onOk ci m3) :
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) onErr onOk m2 := by
  dsimp only [lkExpValCps, lkCps, qi_quotMkCinfoExpSpec]
  refine ⟨H2, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls, vNm, vLps, tyE,
    d.mem (H2, ext) envRaw ⋆ F, hInv2, v2EnvExtSplit_to_extFramed hSp, hNm, hLps, hty,
    qi_mem_reach_rcAddList hNmMem, qi_mem_reach_rcAddList hLpsMem, by fperm hm2,
    fun ok ci err H3 m3 hle3 hInv3 hok3 herr3 hm3 => ?_⟩
  have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H3 :=
    lkHeapLeOn_reach_trans hle1 (hle3.anti fun _ hr =>
      q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv3 := v2AlignEnvInv_mono (ext' := ext) hEnv2 hInv3.1.1 (hle3.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm3' := q4_tz_envMem_swap hm3
  cases ok with
  | false =>
    simp only [↓reduceIte]; exact herr err H3 m3 (herr3 rfl) ⟨hle03, hF0, hN0, hSp, hEnv3, hInv3,
      hm3'⟩
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨_, hci3⟩ := hok3 rfl
    rw [← UnivAlgExprWpBase.rcAddList_cons] at hInv3
    exact hok ci H3 m3 hle3 hci3 ⟨hle03, hF0, hN0, hSp, hEnv3, hInv3, hm3'⟩

private theorem qi_cps_install4 {rt pool envRaw ciQ ciMk ciL ciI nmEq nmI nmL nmMk nmQ :
    BitVec 64} {pre11 : List (BitVec 64)} {H0 H16 : LkHeapMap} {ext0 ext : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m16 : Mem 64} {Q : Post [.bool, i32]} (hrt0 : rt ≠ 0#64)
    (hQiF : lkenv.quotInit = false) (hEqPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hMemQ : nmQ ∈ pre11) (hMemMk : nmMk ∈ pre11) (hMemL : nmL ∈ pre11)
    (hMemI : nmI ∈ pre11) (hMemEq : nmEq ∈ pre11)
    (hMatch16 : qi_envMatches H16 d lkenv)
    (hQ16 : LiveNameIn H16 nmQ (lkStrName1 "Quot"))
    (hMk16 : LiveNameIn H16 nmMk (lkStrName2 "Quot" "mk"))
    (hL16 : LiveNameIn H16 nmL (lkStrName2 "Quot" "lift"))
    (hI16 : LiveNameIn H16 nmI (lkStrName2 "Quot" "ind"))
    (hEq16 : LiveNameIn H16 nmEq (lkStrName1 "Eq"))
    (hCiQ16 : LiveCInfoIn H16 ciQ (.quotInfo lkQuotVal))
    (hCiMk16 : LiveCInfoIn H16 ciMk (.quotInfo lkQuotMkVal))
    (hCiL16 : LiveCInfoIn H16 ciL (.quotInfo lkQuotLiftVal))
    (hCiI16 : LiveCInfoIn H16 ciI (.quotInfo lkQuotIndVal))
    (hSt16 : qi_St rt envRaw H0 ext0 es0 rest F ([ciI, ciL, ciMk, ciQ] ++ pre11) H16 ext d m16)
    (hErrDone : ∀ err H' ext' d' m', err ≠ 0#32 →
      qi_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q (false, err, ()) m')
    (hOkDone : ∀ lkenv' H' ext' d' m', lkEnvAddQuotPure lkenv = .ok lkenv' →
      qi_envMatches H' d' lkenv' →
      qi_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q (true, 0#32, ()) m') :
    let all15 := [ciI, ciL, ciMk, ciQ] ++ pre11
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop := qi_rbUnwindCps rt pool envRaw n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciQ, ())
      (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciMk, ())
      (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciL, ())
      (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciI, ())
      (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envRaw, ()) (fun () =>
    lkCps sfEnvIsEntryCleanLiveRoSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
      let kEnd := qi_rbUnwindCps rt pool envRaw 0#64 0#64 0#64 all15
        (fun () m' => Q (true, 0#32, ()) m')
      if ec ≠ 0#32 then
        lkCps qi_envMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ())
          (fun () => kEnd) mC
      else kEnd mC)))))) m16 := by
  intro all15 rbErr
  have hAQ : nmQ ∈ all15 := List.mem_append_right _ hMemQ
  have hAMk : nmMk ∈ all15 := List.mem_append_right _ hMemMk
  have hAL : nmL ∈ all15 := List.mem_append_right _ hMemL
  have hAI : nmI ∈ all15 := List.mem_append_right _ hMemI
  have hAEq : nmEq ∈ all15 := List.mem_append_right _ hMemEq
  have hNeNames :
      lkStrName1 "Quot" ≠ lkStrName2 "Quot" "mk" ∧
      lkStrName1 "Quot" ≠ lkStrName2 "Quot" "lift" ∧
      lkStrName1 "Quot" ≠ lkStrName2 "Quot" "ind" ∧
      lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "lift" ∧
      lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "ind" ∧
      lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := by
    have hmk : "mk".toUTF8.toList = Env.QuotProofs.lkQuotPackedBytes 2 27501#64 :=
      (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 (2#64 <<< 48 ||| 27501#64) "mk" rfl).symm
    have hlift : "lift".toUTF8.toList = Env.QuotProofs.lkQuotPackedBytes 4 1952868716#64 :=
      (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8
        (4#64 <<< 48 ||| 1952868716#64) "lift" rfl).symm
    have hind : "ind".toUTF8.toList = Env.QuotProofs.lkQuotPackedBytes 3 6581865#64 :=
      (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 (3#64 <<< 48 ||| 6581865#64) "ind" rfl).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; dsimp only [lkStrName1, lkStrName2] at he; cases he
    · intro he; dsimp only [lkStrName1, lkStrName2] at he; cases he
    · intro he; dsimp only [lkStrName1, lkStrName2] at he; cases he
    · intro he; dsimp only [lkStrName2] at he; injection he with _ hs
      rw [hmk, hlift] at hs; exact absurd hs (by decide)
    · intro he; dsimp only [lkStrName2] at he; injection he with _ hs
      rw [hmk, hind] at hs; exact absurd hs (by decide)
    · intro he; dsimp only [lkStrName2] at he; injection he with _ hs
      rw [hlift, hind] at hs; exact absurd hs (by decide)
  have hFindNone : ∀ nm, lkenv.contains nm = false → lkenv.find? nm = none := fun nm hc => by
    simp only [LkEnv.contains, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hc; exact hc
  -- Helper for each of the 4 `quot_add_const` steps!
  have hAddStep : ∀ {Hx extx dx mx ci qv lkeCur} {onE : BitVec 32 → Mem 64 → Prop} {onO : Mem 64 →
    Prop},
      qi_St rt envRaw H0 ext0 es0 rest F all15 Hx extx dx mx →
      qi_envMatches Hx dx lkeCur → lkeCur.find? qv.toConstantVal.name = none →
      LiveCInfoIn Hx ci (.quotInfo qv) → ci ∈ all15 →
      (∀ e Hy exty dy my, e ≠ 0#32 →
        LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList rest all15))) Hx Hy →
        qi_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my → onE e my) →
      (∀ lkeNext Hy exty dy my,
        LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList rest all15))) Hx Hy →
        lkeCur.addConst (.quotInfo qv) = some lkeNext →
        qi_envMatches Hy dy lkeNext →
        qi_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my → onO my) →
      lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ci, ()) onE onO mx := by
    intro Hx extx dx mx ci qv lkeCur onE onO ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩
      hMX hFrX hCiX hMemX hE hO
    dsimp only [lkExpVoidCps, lkCps, qi_quotAddConstSpec]
    have hInvB : v2HeapInv Hx (bagAdd dx.bag (UnivAlgExprWpBase.rcAddList rest all15)) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvX
    refine ⟨Hx, extx, UnivAlgExprWpBase.rcAddList rest all15, qv, dx, lkeCur, F, hrt0, hEnvX,
      hMX, hFrX, hCiX, qi_mem_reach_rcAddList hMemX, hInvB, hSpX, hmX,
      fun ok err Hy exty dy my hleXY hFxy hNxy hSpY hEnvY hInvY hOkY hErrY hmY => ?_⟩
    have hInvY' : v2HeapInv Hy (UnivAlgExprWpBase.rcAddList (bagAdd dy.bag rest) all15) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvY
    have hStY : qi_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my :=
      ⟨lkHeapLeOn_reach_trans hleX (hleXY.anti fun _ hr => q4_reach_mono_rcAddList hr),
       fun q c hq h0 => hFxy q c hq (hFX q c hq h0),
       qi_extNew_trans hNX hNxy, hSpY, hEnvY, hInvY', hmY⟩
    cases ok with
    | false => simp only [↓reduceIte]; exact hE err Hy exty dy my (hErrY rfl) hleXY hStY
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨lkeNext, hAddNext, hMatchNext⟩ := hOkY rfl
      exact hO lkeNext Hy exty dy my hleXY hAddNext hMatchNext hStY
  -- Install all 4 constants (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`)!
  refine hAddStep hSt16 hMatch16 (hFindNone _ hFrQ) hCiQ16 (by simp [all15])
    (fun e _ _ _ _ he _ hS => qi_rbUnwind_err hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0)
    fun lke17 H17 ext17 d17 m17 hle17 hAdd17 hMatch17 hSt17 => ?_
  have hFrMk17 : lke17.find? (lkStrName2 "Quot" "mk") = none := by
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotVal, hFindNone _ hFrQ, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd17
    subst hAdd17
    simp only [LkEnv.find?, List.find?_cons]
    rw [beq_false_of_ne hNeNames.1]; exact hFindNone _ hFrMk
  refine hAddStep hSt17 hMatch17 hFrMk17
    (liveCInfoIn_mono_on hle17 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [all15])) hCiMk16)
    (by simp [all15])
    (fun e _ _ _ _ he hleE hS => qi_rbUnwind_err hS (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨lkStrName1 "Quot", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle17 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAQ) hQ16,
        hAQ⟩)
      fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0)
    fun lke18 H18 ext18 d18 m18 hle18 hAdd18 hMatch18 hSt18 => ?_
  have hle16_18 := lkHeapLeOn_reach_trans hle17 hle18
  have hFrL18 : lke18.find? (lkStrName2 "Quot" "lift") = none := by
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotVal, hFindNone _ hFrQ, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd17
    subst hAdd17
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotMkVal, hFrMk17, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd18
    subst hAdd18
    simp only [LkEnv.find?, List.find?_cons]
    rw [beq_false_of_ne hNeNames.2.2.2.1, beq_false_of_ne hNeNames.2.1]; exact hFindNone _ hFrL
  refine hAddStep hSt18 hMatch18 hFrL18
    (liveCInfoIn_mono_on hle16_18 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [all15])) hCiL16)
    (by simp [all15])
    (fun e _ _ _ _ he hleE hS => qi_rbUnwind_err hS (Or.inl rfl)
      (Or.inr ⟨lkStrName2 "Quot" "mk", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle16_18 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAMk) hMk16,
        hAMk⟩)
      (Or.inr ⟨lkStrName1 "Quot", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle16_18 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAQ) hQ16,
        hAQ⟩)
      fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0)
    fun lke19 H19 ext19 d19 m19 hle19 hAdd19 hMatch19 hSt19 => ?_
  have hle16_19 := lkHeapLeOn_reach_trans hle16_18 hle19
  have hFrI19 : lke19.find? (lkStrName2 "Quot" "ind") = none := by
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotVal, hFindNone _ hFrQ, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd17
    subst hAdd17
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotMkVal, hFrMk17, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd18
    subst hAdd18
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotLiftVal, hFrL18, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd19
    subst hAdd19
    simp only [LkEnv.find?, List.find?_cons]
    rw [beq_false_of_ne hNeNames.2.2.2.2.2, beq_false_of_ne hNeNames.2.2.2.2.1,
      beq_false_of_ne hNeNames.2.2.1]
    exact hFindNone _ hFrI
  refine hAddStep hSt19 hMatch19 hFrI19
    (liveCInfoIn_mono_on hle16_19 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [all15])) hCiI16)
    (by simp [all15])
    (fun e _ _ _ _ he hleE hS => qi_rbUnwind_err hS
      (Or.inr ⟨lkStrName2 "Quot" "lift", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle16_19 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAL) hL16,
        hAL⟩)
      (Or.inr ⟨lkStrName2 "Quot" "mk", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle16_19 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAMk) hMk16,
        hAMk⟩)
      (Or.inr ⟨lkStrName1 "Quot", liveNameIn_mono_on (lkHeapLeOn_reach_trans hle16_19 hleE)
        (heapClosed_reach _ _) (qi_mem_reach_rcAddList hAQ) hQ16,
        hAQ⟩)
      fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0)
    fun lke20 H20 ext20 d20 m20 hle20 hAdd20 hMatch20 hSt20 => ?_
  have hle16_20 := lkHeapLeOn_reach_trans hle16_19 hle20
  -- Mark `quotInit` (`lke21 := { lke20 with quotInit := true }`),
  -- which equals `lkEnvAddQuotPure lkenv`!
  let lke21 : LkEnv := { lke20 with quotInit := true }
  have hPureOk : lkEnvAddQuotPure lkenv = .ok lke21 := by
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotVal, hFindNone _ hFrQ, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd17
    subst hAdd17
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotMkVal, hFrMk17, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd18
    subst hAdd18
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotLiftVal, hFrL18, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd19
    subst hAdd19
    simp only [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkQuotIndVal, hFrI19, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd20
    subst hAdd20
    unfold lkEnvAddQuotPure
    simp only [hQiF, Bool.false_eq_true, ↓reduceIte, hEqPure, Bool.not_true, hFrQ, hFrMk, hFrL,
      hFrI, Bool.or_false, lke21, lkQuotVal, lkQuotMkVal, lkQuotLiftVal, lkQuotIndVal]
  rcases hSt20 with ⟨hle20', hF20, hN20, hSp20, hEnv20, hInv20, hm20⟩
  dsimp only [lkCps, lkEnvMarkQuotInitSpec]
  let d21 : LkDecodeEnvData := { d20 with qi := d20.qi ||| 1#32, ver := d20.ver + 1#64 }
  have hEnv21 : v2AlignEnvInv (H20, ext20) envRaw d21 := hEnv20
  have hSp21 : v2EnvExtSplit ext20 envRaw d21 F := hSp20
  have hMatch21 : qi_envMatches H20 d21 lke21 :=
    ⟨by dsimp only [d21, lke21]
        have hbit : ((d20.qi ||| 1#32) &&& 1#32) = 1#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero => simp
          | succ j =>
            have h0 : Nat.testBit 1 (j + 1) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.div_eq_of_lt (by have := Nat.le_self_pow (Nat.succ_ne_zero j) 2; omega)]
              rfl
            simp [BitVec.getLsbD_ofNat, h0]
        rw [hbit]; decide,
     hMatch20.2.1, hMatch20.2.2.1, hMatch20.2.2.2⟩
  have hMarkBody : ∀ m21,
      (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ d21.mem (H20, ext20) envRaw ⋆ F) m21 →
      lkCps sfEnvIsEntryCleanLiveRoSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := qi_rbUnwindCps rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps qi_envMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC) m21 := by
    intro m21 hm21'
    have hinvL21 := lkTwoZoneExt_to_liveHeapInv (by fperm hm21') hInv20.1.2.2.2.2.2.1
    obtain ⟨Slack21, _, hmSp21⟩ := q4_env_split_clean hEnv21.1 (by fperm hm21' :
      (d21.mem (H20, ext20) envRaw ⋆ (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
    obtain ⟨hsl21, hcapP21, hKeys21⟩ := q4_env_table_props hEnv21.1
    dsimp only [lkCps, sfEnvIsEntryCleanLiveRoSpec]
    refine ⟨rt, H20, lkStrName1 "Eq", d21.es, d21.cap, d21.len, d21.tombs, d21.ver, d21.upGen,
      d21.qi, d21.tl, d21.slots, hinvL21,
      liveNameIn_mono_on hle16_20 (heapClosed_reach _ _)
        (qi_mem_reach_rcAddList hAEq) hEq16,
      ⟨hEnv21.1.1, hsl21, hcapP21, hKeys21, _, by fperm hmSp21⟩, fun ec => ?_⟩
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec]
      dsimp only [qi_envMarkQuotClean4Spec]
      have hInv21B : v2HeapInv H20 (bagAdd d21.bag (UnivAlgExprWpBase.rcAddList rest all15)) :=
        v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv20
      refine ⟨rt, H20, ext20, UnivAlgExprWpBase.rcAddList rest all15, d21, lke21,
        lkStrName1 "Quot", lkStrName2 "Quot" "mk", lkStrName2 "Quot" "lift",
        lkStrName2 "Quot" "ind", F, hEnv21, hMatch21, hInv21B,
        liveNameIn_mono_on hle16_20 (heapClosed_reach _ _)
          (qi_mem_reach_rcAddList hAQ) hQ16,
        liveNameIn_mono_on hle16_20 (heapClosed_reach _ _)
          (qi_mem_reach_rcAddList hAMk) hMk16,
        liveNameIn_mono_on hle16_20 (heapClosed_reach _ _)
          (qi_mem_reach_rcAddList hAL) hL16,
        liveNameIn_mono_on hle16_20 (heapClosed_reach _ _)
          (qi_mem_reach_rcAddList hAI) hI16,
        hm21', fun d22 m22 hbag22 hes22 hEnv22 hMatch22 hm22 => ?_⟩
      have hSp22 : v2EnvExtSplit ext20 envRaw d22 F := fun q c hq => by
        rcases hSp21 q c hq with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hes22 ▸ h2))
        · exact Or.inr (Or.inr h3)
      dsimp only [qi_rbUnwindCps, lkCps, qi_envEraseOptSpec]
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      exact qi_decList_ok
        (fun H' ext' d' m' hSt' hm' => hOkDone lke21 H' ext' d' m' hPureOk hm' hSt')
        all15 ⟨hle20', hF20, hes22 ▸ hN20, hSp22, hEnv22, hbag22 ▸ hInv20, hm22⟩ hMatch22
    · rw [ite_eq_right hec]
      dsimp only [qi_rbUnwindCps, lkCps, qi_envEraseOptSpec]
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      exact qi_decList_ok (d := d21)
        (fun H' ext' d' m' hSt' hm' => hOkDone lke21 H' ext' d' m' hPureOk hm' hSt')
        all15 ⟨hle20', hF20, hN20, hSp21, hEnv21, hInv20, hm21'⟩ hMatch21
  obtain ⟨mE0, mR0, hu0, hd0, hmE0, hmR0⟩ := sep_iff.mp (by fperm hm20 :
    (d20.mem (H20, ext20) envRaw ⋆ (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m20)
  unfold LkDecodeEnvData.mem at hmE0
  by_cases hes : d20.es = 0#64
  · rw [ite_eq_left hes] at hmE0
    have h0 := sep_iff.mpr ⟨mE0, mR0, hu0, hd0, hmE0.2.2, hmR0⟩
    unfold lkEnvFullMem lkEnvStructMem at h0
    refine ⟨d20.qi, d20.ver, _, by fperm h0, fun m21 hm21 => hMarkBody m21 ?_⟩
    obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp (by
      unfold lkEnvFullMem lkEnvStructMem; fperm hm21 :
      (lkEnvFullMem envRaw 0#64 d20.cap d20.len d20.tombs (d20.qi ||| 1#32) d20.tl
        (d20.ver + 1#64) 0#64 d20.upGen ⋆
       (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
    have hE1 : d21.mem (H20, ext20) envRaw m1 := by
      unfold LkDecodeEnvData.mem d21; dsimp only; rw [ite_eq_left hes]; exact ⟨hmE0.1, hmE0.2.1, h1⟩
    have hAll := sep_iff.mpr ⟨m1, m2, hu1, hd1, hE1, h2⟩; fperm hAll
  · rw [ite_eq_right hes] at hmE0
    cases htok : d20.tokEs with
    | none => rw [htok] at hmE0; exact False.elim hmE0
    | some c =>
      rw [htok] at hmE0
      have h0 := sep_iff.mpr ⟨mE0, mR0, hu0, hd0, hmE0.2.2, hmR0⟩
      unfold lkEnvFullMem lkEnvStructMem at h0
      refine ⟨d20.qi, d20.ver, _, by fperm h0, fun m21 hm21 => hMarkBody m21 ?_⟩
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp (by
        unfold lkEnvFullMem lkEnvStructMem; fperm hm21 :
        ((lkEnvFullMem envRaw d20.es d20.cap d20.len d20.tombs (d20.qi ||| 1#32) d20.tl
            (d20.ver + 1#64) 0#64 d20.upGen ⋆
          lkEnvSlots d20.es d20.slots ⋆ lkDecodeModel.rawSlack d20.es (d20.cap.toNat * 32) c) ⋆
         (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
      have hE1 : d21.mem (H20, ext20) envRaw m1 := by
        unfold LkDecodeEnvData.mem d21; dsimp only; rw [ite_eq_right hes, htok]
        exact ⟨hmE0.1, hmE0.2.1, h1⟩
      have hAll := sep_iff.mpr ⟨m1, m2, hu1, hd1, hE1, h2⟩; fperm hAll

private theorem qi_cps_cinfos {rt pool envRaw lpsUV lpsU lvlV lvlU nmV nmU nmEq nmI nmL nmMk nmQ :
    BitVec 64} {H0 H12 : LkHeapMap} {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag}
    {d : LkDecodeEnvData} {lkenv : LkEnv} {F : Mem 64 → Prop} {m12 : Mem 64}
    {Q : Post [.bool, i32]} (hrt0 : rt ≠ 0#64)
    (hQiF : lkenv.quotInit = false) (hEqPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hMatch12 : qi_envMatches H12 d lkenv)
    (hQ12 : LiveNameIn H12 nmQ (lkStrName1 "Quot"))
    (hMk12 : LiveNameIn H12 nmMk (lkStrName2 "Quot" "mk"))
    (hL12 : LiveNameIn H12 nmL (lkStrName2 "Quot" "lift"))
    (hI12 : LiveNameIn H12 nmI (lkStrName2 "Quot" "ind"))
    (hEq12 : LiveNameIn H12 nmEq (lkStrName1 "Eq"))
    (hLu12 : LiveLevelIn H12 lvlU (.param (lkStrName1 "u")))
    (hLv12 : LiveLevelIn H12 lvlV (.param (lkStrName1 "v")))
    (hLpU12 : LiveLpsIn H12 lpsU [lkStrName1 "u"])
    (hLpUV12 : LiveLpsIn H12 lpsUV [lkStrName1 "u", lkStrName1 "v"])
    (hSt12 : qi_St rt envRaw H0 ext0 es0 rest F
      [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] H12 ext d m12)
    (hErrDone : ∀ err H' ext' d' m', err ≠ 0#32 →
      qi_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q (false, err, ()) m')
    (hOkDone : ∀ lkenv' H' ext' d' m',
      lkEnvAddQuotPure lkenv = .ok lkenv' →
      qi_envMatches H' d' lkenv' →
      qi_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q (true, 0#32, ()) m') :
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      qi_decListCps rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop := qi_rbUnwindCps rt pool envRaw n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    lkCps v2QuotMkTypeExactSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ())
      (decErr pre11) fun ciQ =>
    lkCps v2QuotMkMkTypeExactSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps v2QuotMkLiftTypeExactSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps v2QuotMkIndTypeExactSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps qi_quotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciQ, ())
      (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciMk, ())
      (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciL, ())
      (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps qi_quotAddConstSpec (rt, pool, envRaw, ciI, ())
      (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envRaw, ()) (fun () =>
      lkCps sfEnvIsEntryCleanLiveRoSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := qi_rbUnwindCps rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps qi_envMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m12 := by
  let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  have hDec : ∀ ls e Hx mx, e ≠ 0#32 → qi_St rt envRaw H0 ext0 es0 rest F ls Hx ext d mx →
      qi_decListCps rt ls (fun () m'' => Q (false, e, ()) m'') mx :=
    fun ls e _ _ he h => qi_decList_err (fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0) ls h
  -- Step 1: `tQ` + `ciQ` (`lkQuotVal`)
  rcases hSt12 with ⟨hle12, hF12, hN12, hSp12, hEnv12, hInv12, hm12⟩
  dsimp only [lkCps, v2QuotMkTypeExactSpec]
  refine ⟨H12, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) pre11,
    d.mem (H12, ext) envRaw ⋆ F, hInv12, v2EnvExtSplit_to_extFramed hSp12, hLu12,
    qi_mem_reach_rcAddList (by simp [pre11]), by fperm hm12,
    fun tQ H12a m12a hle12a hInv12a htQ hm12a => ?_⟩
  have hle0_12a := lkHeapLeOn_reach_trans hle12 (hle12a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv12a := v2AlignEnvInv_mono (ext' := ext) hEnv12 hInv12a.1.1 (hle12a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm12a' := q4_tz_envMem_swap hm12a
  refine qi_step_mkCinfo hle0_12a hF12 hN12 hSp12 hEnv12a hInv12a hm12a'
    (liveNameIn_mono_on hle12a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hQ12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htQ (fun e _ _ he h => hDec pre11 e _ _ he h)
    fun ciQ H13 m13 hle13 hCiQ hSt13 => ?_
  have hle12_13 := lkHeapLeOn_reach_trans hle12a hle13
  -- Step 2: `tMk` + `ciMk` (`lkQuotMkVal`)
  rcases hSt13 with ⟨hle0_13, hF13, hN13, hSp13, hEnv13, hInv13, hm13⟩
  dsimp only [lkCps, v2QuotMkMkTypeExactSpec]
  refine ⟨H13, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciQ :: pre11),
    d.mem (H13, ext) envRaw ⋆ F, hInv13, v2EnvExtSplit_to_extFramed hSp13,
    liveNameIn_mono_on hle12_13 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hQ12,
    liveLevelIn_mono_on hle12_13 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLu12,
    qi_mem_reach_rcAddList (by simp [pre11]), qi_mem_reach_rcAddList (by simp [pre11]),
    by fperm hm13, fun tMk H13a m13a hle13a hInv13a htMk hm13a => ?_⟩
  have hle0_13a := lkHeapLeOn_reach_trans hle0_13 (hle13a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv13a := v2AlignEnvInv_mono (ext' := ext) hEnv13 hInv13a.1.1 (hle13a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm13a' := q4_tz_envMem_swap hm13a
  have hle12_13a :=
    lkHeapLeOn_reach_trans hle12_13 (hle13a.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
  refine qi_step_mkCinfo hle0_13a hF13 hN13 hSp13 hEnv13a hInv13a hm13a'
    (liveNameIn_mono_on hle12_13a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hMk12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_13a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htMk (fun e _ _ he h => hDec (ciQ :: pre11) e _ _ he h)
    fun ciMk H14 m14 hle14 hCiMk hSt14 => ?_
  have hle13_14 := lkHeapLeOn_reach_trans hle13a hle14
  have hle12_14 :=
    lkHeapLeOn_reach_trans hle12_13 (hle13_14.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
  -- Step 3: `tL` + `ciL` (`lkQuotLiftVal`)
  rcases hSt14 with ⟨hle0_14, hF14, hN14, hSp14, hEnv14, hInv14, hm14⟩
  dsimp only [lkCps, v2QuotMkLiftTypeExactSpec]
  refine ⟨H14, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciMk :: ciQ :: pre11),
    d.mem (H14, ext) envRaw ⋆ F, hInv14, v2EnvExtSplit_to_extFramed hSp14,
    liveNameIn_mono_on hle12_14 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hEq12,
    liveNameIn_mono_on hle12_14 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hQ12,
    liveLevelIn_mono_on hle12_14 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLu12,
    liveLevelIn_mono_on hle12_14 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLv12,
    qi_mem_reach_rcAddList (by simp [pre11]), qi_mem_reach_rcAddList (by simp [pre11]),
    qi_mem_reach_rcAddList (by simp [pre11]), qi_mem_reach_rcAddList (by simp [pre11]),
    by fperm hm14, fun tL H14a m14a hle14a hInv14a htL hm14a => ?_⟩
  have hle0_14a := lkHeapLeOn_reach_trans hle0_14 (hle14a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv14a := v2AlignEnvInv_mono (ext' := ext) hEnv14 hInv14a.1.1 (hle14a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm14a' := q4_tz_envMem_swap hm14a
  have hle12_14a := lkHeapLeOn_reach_trans hle12_14
    (hle14a.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))
  refine qi_step_mkCinfo hle0_14a hF14 hN14 hSp14 hEnv14a hInv14a hm14a'
    (liveNameIn_mono_on hle12_14a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hL12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_14a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLpUV12)
    (by simp [pre11]) htL (fun e _ _ he h => hDec (ciMk :: ciQ :: pre11) e _ _ he h)
    fun ciL H15 m15 hle15 hCiL hSt15 => ?_
  have hle14_15 := lkHeapLeOn_reach_trans hle14a hle15
  have hle12_15 := lkHeapLeOn_reach_trans hle12_14
    (hle14_15.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))
  -- Step 4: `tI` + `ciI` (`lkQuotIndVal`)
  rcases hSt15 with ⟨hle0_15, hF15, hN15, hSp15, hEnv15, hInv15, hm15⟩
  dsimp only [lkCps, v2QuotMkIndTypeExactSpec]
  refine ⟨H15, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciL :: ciMk :: ciQ :: pre11),
    d.mem (H15, ext) envRaw ⋆ F, hInv15, v2EnvExtSplit_to_extFramed hSp15,
    liveNameIn_mono_on hle12_15 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hQ12,
    liveNameIn_mono_on hle12_15 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hMk12,
    liveLevelIn_mono_on hle12_15 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLu12,
    qi_mem_reach_rcAddList (by simp [pre11]), qi_mem_reach_rcAddList (by simp [pre11]),
    qi_mem_reach_rcAddList (by simp [pre11]), by fperm hm15,
    fun tI H15a m15a hle15a hInv15a htI hm15a => ?_⟩
  have hle0_15a := lkHeapLeOn_reach_trans hle0_15 (hle15a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv15a := v2AlignEnvInv_mono (ext' := ext) hEnv15 hInv15a.1.1 (hle15a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm15a' := q4_tz_envMem_swap hm15a
  have hle12_15a := lkHeapLeOn_reach_trans hle12_15
    (hle15a.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr)))
  refine qi_step_mkCinfo hle0_15a hF15 hN15 hSp15 hEnv15a hInv15a hm15a'
    (liveNameIn_mono_on hle12_15a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hI12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_15a (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htI (fun e _ _ he h => hDec (ciL :: ciMk :: ciQ :: pre11) e _ _ he h)
    fun ciI H16 m16 hle16 hCiI hSt16 => ?_
  have hle15_16 := lkHeapLeOn_reach_trans hle15a hle16
  have hle12_16 := lkHeapLeOn_reach_trans hle12_15
    (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1
      hr)))
  have hCiQ16 : LiveCInfoIn H16 ciQ (.quotInfo lkQuotVal) :=
    liveCInfoIn_mono_on (lkHeapLeOn_reach_trans hle13_14 (lkHeapLeOn_reach_trans
      (hle14_15.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
      (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))))
      (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp [pre11])) hCiQ
  have hCiMk16 : LiveCInfoIn H16 ciMk (.quotInfo lkQuotMkVal) :=
    liveCInfoIn_mono_on (lkHeapLeOn_reach_trans hle14_15
      (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 hr))
      (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp [pre11])) hCiMk
  have hCiL16 : LiveCInfoIn H16 ciL (.quotInfo lkQuotLiftVal) :=
    liveCInfoIn_mono_on hle15_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
      (by simp [pre11])) hCiL
  have hCiI16 : LiveCInfoIn H16 ciI (.quotInfo lkQuotIndVal) := hCiI
  have hMatch16 : qi_envMatches H16 d lkenv :=
    qi_envMatches_mono_on (hle12_16.anti fun _ hr =>
      q4_reach_mono_rcAddList (q4_reach_mono_addL hr)) hMatch12
  have hQ16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
    (by simp [pre11])) hQ12
  have hMk16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
    (by simp [pre11])) hMk12
  have hL16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
    (by simp [pre11])) hL12
  have hI16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
    (by simp [pre11])) hI12
  have hEq16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
    (by simp [pre11])) hEq12
  exact qi_cps_install4 hrt0 hQiF hEqPure hFrQ hFrMk hFrL hFrI
    (by simp) (by simp) (by simp) (by simp) (by simp)
    hMatch16 hQ16 hMk16 hL16 hI16 hEq16 hCiQ16 hCiMk16 hCiL16 hCiI16
    hSt16 hErrDone hOkDone

private def qi_leanEnvAddQuotSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 then Q (false, 13#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData)
        (lkenv : LkEnv) (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
        v2HeapInv H (bagAdd envD.bag rest) ∧ v2EnvExtSplit ext envRaw envD F ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
          (envD' : LkDecodeEnvData) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
          (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
          (∀ q c, ext' q = some c →
            (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
            ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
          v2EnvExtSplit ext' envRaw envD' F → v2AlignEnvInv (H', ext') envRaw envD' →
          v2HeapInv H' (bagAdd envD'.bag rest) →
          (ok = false → err ≠ 0#32) →
          (ok = true → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧
            qi_envMatches H' envD' lkenv') →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
          Q (ok, err, ()) m'

private theorem qi_leanEnvAddQuot_to_cps :
    ∀ xs m Q X, qi_leanEnvAddQuotSpec xs m Q X → qi_leanEnvAddQuotCpsSpec xs m Q X := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q _ h
  dsimp only [qi_leanEnvAddQuotSpec, qi_leanEnvAddQuotCpsSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  have ⟨hrt0, henv0⟩ := not_or.mp h0
  rcases h with ⟨H0, ext0, rest, d0, lkenv, F, hEnv0, hMatch0, hInv0, hSp0, hm0, hQ⟩
  have hErrDone : ∀ (err : BitVec 32) H' ext' d' m', err ≠ 0#32 →
      qi_St rt envRaw H0 ext0 d0.es rest F [] H' ext' d' m' → Q (false, err, ()) m' :=
    fun err H' ext' d' m' herr ⟨hle, hF, hN, hSp, hE, hI, hm'⟩ =>
      hQ false err H' ext' d' m' hle hF hN hSp hE (by simpa [UnivAlgExprWpBase.rcAddList] using hI)
        (fun _ => herr) (fun h => by cases h) hm'
  have hOkDone : ∀ (lkenv' : LkEnv) H' ext' d' m',
      lkEnvAddQuotPure lkenv = .ok lkenv' → qi_envMatches H' d' lkenv' →
      qi_St rt envRaw H0 ext0 d0.es rest F [] H' ext' d' m' → Q (true, 0#32, ()) m' :=
    fun lkenv' H' ext' d' m' hPure hM' ⟨hle, hF, hN, hSp, hE, hI, hm'⟩ =>
      hQ true 0#32 H' ext' d' m' hle hF hN hSp hE (by simpa [UnivAlgExprWpBase.rcAddList] using hI)
        (fun h => by cases h) (fun _ => ⟨lkenv', hPure, hM'⟩) hm'
  -- Step 1: `lk_env_is_quot_init`
  obtain ⟨_, _, hmSp0⟩ := q4_env_split_clean hEnv0.1 (by fperm hm0 :
    (d0.mem (H0, ext0) envRaw ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ F)) m)
  dsimp only [lkCps, lkSfEnvIsQuotInitSpec]; rw [ite_eq_right henv0]
  refine ⟨d0.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hmSp0; fperm hmSp0, ?_⟩
  by_cases hqi : (d0.qi &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hqi]
    have hQiT : lkenv.quotInit = true := by
      have h1 := hMatch0.1
      cases hb : lkenv.quotInit
      · rw [hb] at h1; exact absurd (by simpa [bne_iff_ne] using h1) hqi
      · rfl
    exact hQ true 0#32 H0 ext0 d0 m (LkHeapLeOn.refl _ H0) (fun _ _ _ h => h)
      (qi_extNew_refl ext0 d0.es) hSp0 hEnv0 hInv0 (fun h => by cases h)
      (fun _ => ⟨lkenv, by unfold lkEnvAddQuotPure; rw [ite_eq_left hQiT], hMatch0⟩) hm0
  · rw [ite_eq_right hqi]
    have hQiF : lkenv.quotInit = false := by
      have h0' := Classical.not_not.mp hqi
      have := hMatch0.1; rw [h0'] at this; simp at this; exact this
    -- Step 2: `lean__check_eq_type`
    dsimp only [lkExpVoidCps, lkCps, qi_checkEqTypeSpec]
    rw [ite_eq_right h0]
    refine ⟨H0, ext0, rest, d0, lkenv, F, hEnv0, hMatch0, hInv0, v2EnvExtSplit_to_extFramed hSp0,
      hm0, fun ok1 err1 H1 m1 hle1 hEnv1 hMatch1 hInv1 hEqPure hErr1 hm1 => ?_⟩
    cases ok1 with
    | false =>
      simp only [↓reduceIte]
      exact hQ false err1 H1 ext0 d0 m1 (hle1.anti fun _ hr => q4_reach_mono_add hr)
        (fun _ _ _ h => h) (qi_extNew_refl ext0 d0.es) hSp0 hEnv1 hInv1
        (fun _ => hErr1 rfl) (fun h => by cases h) hm1
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hEqOk := hEqPure rfl
      have hSt1 : qi_St rt envRaw H0 ext0 d0.es rest F [] H1 ext0 d0 m1 :=
        ⟨hle1.anti fun _ hr => q4_reach_mono_add hr, fun _ _ _ h => h, qi_extNew_refl ext0 d0.es,
         hSp0, hEnv1, by simpa [UnivAlgExprWpBase.rcAddList] using hInv1, hm1⟩
      have hDec : ∀ ls e Hx mx, e ≠ 0#32 → qi_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          qi_decListCps rt ls (fun () m'' => Q (false, e, ()) m'') mx :=
        fun ls e _ _ he h => qi_decList_err (fun _ _ _ _ h0 => hErrDone e _ _ _ _ he h0) ls h
      have hMkNm : ∀ {ls Hx mx pre vPre spec} {onE : BitVec 32 → Mem 64 → Prop}
          {onO : BitVec 64 → Mem 64 → Prop},
          LkQuotNameSpecOk spec → LiveNameIn Hx pre vPre → (pre = 1#64 ∨ pre ∈ ls) →
          qi_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ e Hy my, e ≠ 0#32 → qi_St rt envRaw H0 ext0 d0.es rest F ls Hy ext0 d0 my → onE e my) →
          (∀ nm Hy my,
            LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls)))
              Hx Hy → LiveNameIn Hy nm (v2QuotPackedName vPre spec) →
            qi_St rt envRaw H0 ext0 d0.es rest F (nm :: ls) Hy ext0 d0 my → onO nm my) →
          lkExpValCps qi_quotMkNameExpSpec (rt, pre, spec, ()) onE onO mx := by
        intro ls Hx mx pre vPre spec onE onO hSpOk hPre hPreM
          ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩ hE hO
        dsimp only [lkExpValCps, lkCps, qi_quotMkNameExpSpec]
        refine ⟨Hx, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls, vPre,
          d0.mem (Hx, ext0) envRaw ⋆ F, hSpOk, hInvX, v2EnvExtSplit_to_extFramed hSpX, hPre,
          fun hne => qi_mem_reach_rcAddList (hPreM.resolve_left hne), by fperm hmX,
          fun ok r e Hy my hleY hInvY hokY herrY hmY => ?_⟩
        have hle0Y := lkHeapLeOn_reach_trans hleX (hleY.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_add hr))
        have hEnvY := v2AlignEnvInv_mono (ext' := ext0) hEnvX hInvY.1.1 (hleY.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        have hmY' := q4_tz_envMem_swap hmY
        cases ok with
        | false =>
          simp only [↓reduceIte]
          exact hE e Hy my (herrY rfl) ⟨hle0Y, hFX, hNX, hSpX, hEnvY, hInvY, hmY'⟩
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨_, hnmV⟩ := hokY rfl
          rw [← UnivAlgExprWpBase.rcAddList_cons] at hInvY
          exact hO r Hy my hleY hnmV ⟨hle0Y, hFX, hNX, hSpX, hEnvY, hInvY, hmY'⟩
      have hFreshStep : ∀ {ls Hx mx nm nmV} {onE : BitVec 32 → Mem 64 → Prop} {onO : Mem 64 → Prop},
          qi_envMatches Hx d0 lkenv → LiveNameIn Hx nm nmV → nm ∈ ls →
          qi_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ e, e ≠ 0#32 → onE e mx) → (lkenv.contains nmV = false → onO mx) →
          lkExpVoidCps qi_quotCheckFreshSpec (rt, pool, envRaw, nm, ()) onE onO mx := by
        intro ls Hx mx nm nmV onE onO hMX hnm hmem ⟨_, _, _, _, hEnvX, hInvX, hmX⟩ hE hO
        dsimp only [lkExpVoidCps, lkCps, qi_quotCheckFreshSpec]
        have hInvB : v2HeapInv Hx (bagAdd d0.bag (UnivAlgExprWpBase.rcAddList rest ls)) :=
          v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvX
        refine ⟨Hx, ext0, UnivAlgExprWpBase.rcAddList rest ls, nmV, d0, lkenv, F, hEnvX.1, hMX,
          hnm, qi_mem_reach_rcAddList hmem, hInvB, hmX, fun ok e hfr he => ?_⟩
        cases ok with
        | false => simp only [↓reduceIte]; exact hE e (he rfl)
        | true => simp only [Bool.true_eq_false, ↓reduceIte]; exact hO (hfr rfl)
      -- Allocate 4 Quot names (`nmQ`, `nmMk`, `nmL`, `nmI`)
      refine hMkNm (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl (Or.inl rfl) hSt1
        (fun e _ _ he h => hErrDone e _ _ _ _ he h) fun nmQ H2 m2 hle2 hQ2 hSt2 => ?_
      rw [qi_packed_quot] at hQ2
      refine hMkNm (by unfold LkQuotNameSpecOk; decide) hQ2 (Or.inr (by simp)) hSt2
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmMk H3 m3 hle3 hMk3 hSt3 => ?_
      rw [qi_packed_quot_mk] at hMk3
      have hQ3 := liveNameIn_mono_on hle3 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ2
      refine hMkNm (by unfold LkQuotNameSpecOk; decide) hQ3 (Or.inr (by simp)) hSt3
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmL H4 m4 hle4 hL4 hSt4 => ?_
      rw [qi_packed_quot_lift] at hL4
      have hQ4 := liveNameIn_mono_on hle4 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ3
      have hMk4 := liveNameIn_mono_on hle4 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk3
      refine hMkNm (by unfold LkQuotNameSpecOk; decide) hQ4 (Or.inr (by simp)) hSt4
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmI H5 m5 hle5 hI5 hSt5 => ?_
      rw [qi_packed_quot_ind] at hI5
      have hle1_5 : LkHeapLeOn (HeapReach H1 (rcSupp d0.bag)) H1 H5 :=
        lkHeapLeOn_reach_trans
          (hle2.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
          (lkHeapLeOn_reach_trans
            (hle3.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
            (lkHeapLeOn_reach_trans
              (hle4.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
              (hle5.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))))
      have hMatch5 := qi_envMatches_mono_on hle1_5 hMatch1
      have hQ5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ4
      have hMk5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk4
      have hL5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL4
      -- 4 freshness checks!
      refine hFreshStep hMatch5 hQ5 (by simp) hSt5 (fun e he => hDec _ e _ _ he hSt5) fun hFrQ => ?_
      refine hFreshStep hMatch5 hMk5 (by simp) hSt5
        (fun e he => hDec _ e _ _ he hSt5) fun hFrMk => ?_
      refine hFreshStep hMatch5 hL5 (by simp) hSt5 (fun e he => hDec _ e _ _ he hSt5) fun hFrL => ?_
      refine hFreshStep hMatch5 hI5 (by simp) hSt5 (fun e he => hDec _ e _ _ he hSt5) fun hFrI => ?_
      -- Allocate `nmEq`, `nmU`, `nmV`
      refine hMkNm (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl (Or.inl rfl) hSt5
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmEq H6 m6 hle6 hEq6 hSt6 => ?_
      rw [qi_packed_eq] at hEq6
      have hQ6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ5
      have hMk6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk5
      have hL6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL5
      have hI6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI5
      refine hMkNm (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl (Or.inl rfl) hSt6
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmU H7 m7 hle7 hU7 hSt7 => ?_
      rw [qi_packed_u] at hU7
      have hQ7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ6
      have hMk7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk6
      have hL7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL6
      have hI7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI6
      have hEq7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hEq6
      refine hMkNm (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl (Or.inl rfl) hSt7
        (fun e _ _ he h => hDec _ e _ _ he h) fun nmV H8 m8 hle8 hV8 hSt8 => ?_
      rw [qi_packed_v] at hV8
      have hQ8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ7
      have hMk8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk7
      have hL8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL7
      have hI8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI7
      have hEq8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hEq7
      have hU8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hU7
      have hMatch8 := qi_envMatches_mono_on (lkHeapLeOn_reach_trans
        (hle6.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        (lkHeapLeOn_reach_trans
          (hle7.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
          (hle8.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr)))) hMatch5
      have hIncParam : ∀ {ls Hx mx nm nmV} {K : BitVec 64 → Mem 64 → Prop},
          LiveNameIn Hx nm nmV → nm ∈ ls → qi_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ Hy my, qi_St rt envRaw H0 ext0 d0.es rest F ls Hy ext0 d0 my → K 0#64 my) →
          (∀ lv Hy my,
            LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls)))
              Hx Hy → LiveLevelIn Hy lv (.param nmV) →
            qi_St rt envRaw H0 ext0 d0.es rest F (lv :: ls) Hy ext0 d0 my → K lv my) →
          lkCps lkIncSpec (nm, ()) (fun () =>
            lkCps v2LevelMkParamSpec (rt, nm, ()) (fun (lv, ()) => K lv)) mx := by
        intro ls Hx mx nm nmV K hnm hmem ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩ hOom hOk
        dsimp only [lkCps]
        refine v2HeapInv_inc hInvX (q4_live_of_reach hInvX (qi_mem_reach_rcAddList hmem))
          (Or.inr (Or.inr (qi_mem_reach_rcAddList hmem))) (by fperm hmX)
          fun mY hleY hInvY hmY => ?_
        let Hy := Hx.incAtN nm 1
        dsimp only [lkCps, v2LevelMkParamSpec]
        refine ⟨Hy, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls, nmV,
          d0.mem (Hx, ext0) envRaw ⋆ F, hInvY, v2EnvExtSplit_to_extFramed hSpX,
          liveNameIn_mono hleY hnm, hmY, fun lv Hz mz hleZ hInvZ hlv hmZ => ?_⟩
        have hleXZ := lkHeapLeOn_reach_trans hleY.to_on hleZ
        have hle0Z := lkHeapLeOn_reach_trans hleX (hleXZ.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_add hr))
        have hEnvZ := v2AlignEnvInv_mono (ext' := ext0) hEnvX hInvZ.1.1 (hleXZ.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        have hmZ' := q4_tz_envMem_swap hmZ
        by_cases hlv0 : lv = 0#64
        · subst hlv0; rw [ite_eq_left rfl] at hInvZ
          exact hOom Hz mz ⟨hle0Z, hFX, hNX, hSpX, hEnvZ, hInvZ, hmZ'⟩
        · rw [ite_eq_right hlv0, ← UnivAlgExprWpBase.rcAddList_cons] at hInvZ
          exact hOk lv Hz mz hleXZ (hlv hlv0) ⟨hle0Z, hFX, hNX, hSpX, hEnvZ, hInvZ, hmZ'⟩
      -- `lvlU`, `lvlV`, `lpsU`, `lpsUV`
      refine hIncParam hU8 (by simp) hSt8
        (fun _ _ h => by rw [ite_eq_left rfl]; exact hDec _ 15#32 _ _ (by decide) h)
        fun lvlU H9 m9 hle9 hLu9 hSt9 => ?_
      by_cases hlu0 : lvlU = 0#64
      · rw [ite_eq_left hlu0]; exact hDec _ 15#32 _ _ (by decide) (by
          rcases hSt9 with ⟨a, b, n0, c, d1, hI9, hm9⟩
          rw [UnivAlgExprWpBase.rcAddList_cons, hlu0] at hI9
          exact ⟨a, b, n0, c, d1, v2HeapInv_weaken
            (fun q => by unfold rcAdd1; split <;> omega) hI9, hm9⟩)
      rw [ite_eq_right hlu0]
      have hQ9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ8
      have hMk9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk8
      have hL9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL8
      have hI9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI8
      have hEq9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hEq8
      have hU9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hU8
      have hV9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hV8
      refine hIncParam hV9 (by simp) hSt9
        (fun _ _ h => by rw [ite_eq_left rfl]; exact hDec _ 15#32 _ _ (by decide) h)
        fun lvlV H10 m10 hle10 hLv10 hSt10 => ?_
      by_cases hlv0 : lvlV = 0#64
      · rw [ite_eq_left hlv0]; exact hDec _ 15#32 _ _ (by decide) (by
          rcases hSt10 with ⟨a, b, n0, c, d1, hI10, hm10⟩
          rw [UnivAlgExprWpBase.rcAddList_cons, hlv0] at hI10
          exact ⟨a, b, n0, c, d1, v2HeapInv_weaken
            (fun q => by dsimp only; unfold rcAdd1; split <;> omega) hI10, hm10⟩)
      rw [ite_eq_right hlv0]
      have hQ10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ9
      have hMk10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk9
      have hL10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL9
      have hI10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI9
      have hEq10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hEq9
      have hU10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hU9
      have hV10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hV9
      have hLu10 := liveLevelIn_mono_on hle10 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hLu9
      rcases hSt10 with ⟨hle0_10, hF10, hN10, hSp10, hEnv10, hInv10, hm10⟩
      dsimp only [lkCps]
      refine v2HeapInv_inc hInv10 (q4_live_of_reach hInv10 (qi_mem_reach_rcAddList (by simp)))
        (Or.inr (Or.inr (qi_mem_reach_rcAddList (by simp)))) (by fperm hm10)
        fun m10a hle10a hInv10a hm10a => ?_
      let H10a := H10.incAtN nmU 1
      dsimp only [lkCps, v2ListConsSpec]
      refine ⟨H10a, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest)
          [lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ], lkStrName1 "u", [],
        d0.mem (H10, ext0) envRaw ⋆ F, v2HeapInv_add_scalar hInv10a (Or.inr (by decide)),
        v2EnvExtSplit_to_extFramed hSp10, liveNameIn_mono hle10a hU10, rfl, hm10a,
        fun lpsU H11 m11 hle11 hInv11 hlpsU hm11 => ?_⟩
      have hle10_11 := lkHeapLeOn_reach_trans hle10a.to_on hle11
      have hle0_11 := lkHeapLeOn_reach_trans hle0_10 (hle10_11.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_add hr))
      have hEnv11 := v2AlignEnvInv_mono (ext' := ext0) hEnv10 hInv11.1.1 (hle10_11.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
      have hm11' := q4_tz_envMem_swap hm11
      by_cases hlpu0 : lpsU = 0#64
      · rw [ite_eq_left hlpu0]; rw [ite_eq_left hlpu0] at hInv11
        exact hDec _ 15#32 H11 m11 (by decide) ⟨hle0_11, hF10, hN10, hSp10, hEnv11, hInv11, hm11'⟩
      rw [ite_eq_right hlpu0]; rw [ite_eq_right hlpu0, ← UnivAlgExprWpBase.rcAddList_cons] at hInv11
      have hQ11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hQ10
      have hMk11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hMk10
      have hL11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hL10
      have hI11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hI10
      have hEq11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hEq10
      have hU11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hU10
      have hV11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
        (by simp)) hV10
      have hLu11 := liveLevelIn_mono_on hle10_11 (heapClosed_reach _ _)
        (qi_mem_reach_rcAddList (by simp)) hLu10
      have hLv11 := liveLevelIn_mono_on hle10_11 (heapClosed_reach _ _)
        (qi_mem_reach_rcAddList (by simp)) hLv10
      dsimp only [v2QuotMkLpsUvSpec]
      refine ⟨H11, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest)
          [lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ], lkStrName1 "u", lkStrName1 "v",
        d0.mem (H11, ext0) envRaw ⋆ F, hInv11, v2EnvExtSplit_to_extFramed hSp10, hU11, hV11,
        qi_mem_reach_rcAddList (by simp), qi_mem_reach_rcAddList (by simp), by fperm hm11',
        fun lpsUV H12 m12 hle12 hInv12 hlpsUV hm12 => ?_⟩
      have hle0_12 := lkHeapLeOn_reach_trans hle0_11 (hle12.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_add hr))
      have hEnv12 := v2AlignEnvInv_mono (ext' := ext0) hEnv11 hInv12.1.1 (hle12.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
      have hm12' := q4_tz_envMem_swap hm12
      by_cases hlpuv0 : lpsUV = 0#64
      · rw [ite_eq_left hlpuv0]; rw [hlpuv0, qb_optAdd_0] at hInv12
        exact hDec _ 15#32 H12 m12 (by decide) ⟨hle0_12, hF10, hN10, hSp10, hEnv12, hInv12, hm12'⟩
      rw [ite_eq_right hlpuv0]
      rw [qb_optAdd_ne hlpuv0, ← UnivAlgExprWpBase.rcAddList_cons] at hInv12
      have hMatch12 := qi_envMatches_mono_on (lkHeapLeOn_reach_trans
        (hle9.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        (lkHeapLeOn_reach_trans
          (hle10.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
          (lkHeapLeOn_reach_trans
            (hle10_11.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
            (hle12.anti fun _ hr => q4_reach_mono_rcAddList (q4_reach_mono_addL hr))))) hMatch8
      exact qi_cps_cinfos hrt0 hQiF hEqOk hFrQ hFrMk hFrL hFrI hMatch12
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hQ11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hMk11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hL11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hI11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hEq11)
        (liveLevelIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hLu11)
        (liveLevelIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList (by simp)) hLv11)
        (liveLpsIn_mono_on hle12 (heapClosed_reach _ _) (qi_mem_reach_rcAddList
          (by simp)) (hlpsU hlpu0))
        (hlpsUV hlpuv0) ⟨hle0_12, hF10, hN10, hSp10, hEnv12, hInv12, hm12'⟩ hErrDone hOkDone

private theorem qi_has_env_add_quot_sound (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot"
      ((fun (rt, _pool, envRaw, ()) m Q _ =>
        if rt = 0#64 ∨ envRaw = 0#64 then Q (13#32, ()) m
        else
          ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData)
            (lkenv : LkEnv) (F : Mem 64 → Prop),
            v2AlignEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
            v2HeapInv H (bagAdd envD.bag rest) ∧ v2EnvExtSplit ext envRaw envD F ∧
            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
            ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
              (envD' : LkDecodeEnvData) (m' : Mem 64),
              LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
              (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
              (∀ q c, ext' q = some c →
                (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
                ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
              v2EnvExtSplit ext' envRaw envD' F → v2AlignEnvInv (H', ext') envRaw envD' →
              v2HeapInv H' (bagAdd envD'.bag rest) →
              (rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧
                qi_envMatches H' envD' lkenv') →
              (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
              Q (rc, ()) m') : Spec [i64, i64, i64] [i32]) := by
  have hQ : List.Sublist [lean__env_add_quot, lk_env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lean__env_add_quot" || f.name == "lk_env_add_quot") rfl
  have hSub : List.Sublist ([lean__env_add_quot] ++ [lk_env_add_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lean__env_add_quot]) (f := lk_env_add_quot)
    hSub (by t_kernel_rfl) (lkQuot_fns_wf lk_env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_env_add_quot]; rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q hs
  unfold Func.wp lk_env_add_quot_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply qi_has_lean_env_add_quot_cps ro hnd
    dsimp only [vals, Arg.val]
    refine qi_leanEnvAddQuot_to_cps (rt, pool, envRaw, ()) m _ _ ?_
    dsimp only [qi_leanEnvAddQuotSpec]
    by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
    · rw [ite_eq_left h0] at hs ⊢; sym => fsteps
    · rw [ite_eq_right h0] at hs ⊢
      rcases hs with ⟨H, ext, rest, envD, lkenv, F, hEnv, hMatch, hInv, hSp, hm, hK⟩
      refine ⟨H, ext, rest, envD, lkenv, F, hEnv, hMatch, hInv, hSp, hm,
        fun ok err H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv' hErr hOk hm' => ?_⟩
      cases ok
      · have h1 := hK err H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv'
          (fun h0' => absurd h0' (hErr rfl)) hm'
        clear hK; sym => fsteps
      · have h1 := hK 0#32 H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv'
          (fun _ => hOk rfl) hm'
        clear hK; sym => fsteps

/-! ## 3. Direct `.quotDecl` Lifter in `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` -/

public section


/-- **Unconditional `quotInit = false` Compiled `lk_env_add_quot` Soundness on Aligned Two-Zone
  State
(`sfV2Align_envAddQuot_sound_initFalse`):**
executes REAL compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` on the concrete aligned
two-zone state (`LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv + v2EnvExtSplit`) for the
`quotInit = false` first-time `.quotDecl` initialization branch (**ARBITRARY `ext`**, ZERO
`hQuotInitFalse`, ZERO `¬ MultiMayOom`, ZERO `lkDecCoreSpec`!) and delivers
`rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧ ...`! -/
theorem sfV2Align_envAddQuot_sound_initFalse (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {ext : AllocMap}
    {rest : Bag} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hQiFalse : (ed.qi &&& 1#32) = 0#32)
    (hEnv : v2AlignEnvInv (H, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hInv : v2HeapInv H (bagAdd ed.bag rest))
    (hSp : v2EnvExtSplit ext envPtr ed F)
    (hLoopInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c →
        (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ ((ed.es ≠ 0#64 → q ≠ ed.es) ∧ ext q = some c)) →
      v2EnvExtSplit ext' envPtr ed' F →
      v2AlignEnvInv (H', ext') envPtr ed' →
      v2HeapInv H' (bagAdd ed'.bag rest) →
      (rc = 0#32 → ∃ (lkenv' : LkEnv) (F_sl : Mem 64 → Prop),
        lkenv.quotInit = false ∧
        lkEnvAddQuotPure lkenv = .ok lkenv' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆ F ⋆ F_sl) m') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envPtr ⋆ F) m' →
      Q (rc, ()) m') :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot" [i64, i64, i64] [i32]
      (rt, 0#64, envPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hMatch := qi_envMatches_of_loopInv hEnv hRef hInv (by fperm hm) hLoopInv
  have hQiLkF : lkenv.quotInit = false := by
    have := hMatch.1; rw [hQiFalse] at this; simp at this; exact this
  refine qi_has_env_add_quot_sound ro hnd (rt, 0#64, envPtr, ()) m Q (fun _ _ _ _ => False) ?_
  dsimp only; rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnv.1.1⟩)]
  refine ⟨H, ext, rest, ed, lkenv, F, hEnv, hMatch, hInv, hSp, hm,
    fun rc H' ext' ed' m' hle hFk hNew hSp' hEnv' hInv' hOk hm' =>
      hQ rc H' ext' ed' m' hle hFk hNew hSp' hEnv' hInv' (fun hrc0 => ?_) hm'⟩
  obtain ⟨lkenv', hPure, hMatch'⟩ := hOk hrc0
  obtain ⟨F_sl, hCore⟩ := qi_to_liveEnvCore hInv'.1.2.2.2.2.2.1 hEnv' hMatch' hm'
  exact ⟨lkenv', F_sl, hQiLkF, hPure, hCore⟩

/-- **Unconditional Compiled `lk_env_add_quot` Soundness (BOTH `quotInit = false` AND `true`!)
(`sfV2Align_envAddQuot_sound_uncond`):**
discharges REAL compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` across BOTH
`quotInit = false` AND `quotInit = true` on the concrete aligned two-zone state with ZERO
`hQuotInitFalse`! -/
theorem sfV2Align_envAddQuot_sound_uncond (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {ext : AllocMap}
    {rest : Bag} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64)
    (hEnv : v2AlignEnvInv (H, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hInv : v2HeapInv H (bagAdd ed.bag rest))
    (hSp : v2EnvExtSplit ext envPtr ed F)
    (hLoopInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c →
        (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ ((ed.es ≠ 0#64 → q ≠ ed.es) ∧ ext q = some c)) →
      v2EnvExtSplit ext' envPtr ed' F →
      v2AlignEnvInv (H', ext') envPtr ed' →
      v2HeapInv H' (bagAdd ed'.bag rest) →
      (rc = 0#32 → ∃ (lkenv' : LkEnv) (F_sl : Mem 64 → Prop),
        lkEnvAddQuotPure lkenv = .ok lkenv' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆ F ⋆ F_sl) m') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envPtr ⋆ F) m' →
      Q (rc, ()) m') :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot" [i64, i64, i64] [i32]
      (rt, 0#64, envPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hMatch := qi_envMatches_of_loopInv hEnv hRef hInv (by fperm hm) hLoopInv
  refine qi_has_env_add_quot_sound ro hnd (rt, 0#64, envPtr, ()) m Q (fun _ _ _ _ => False) ?_
  dsimp only; rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnv.1.1⟩)]
  refine ⟨H, ext, rest, ed, lkenv, F, hEnv, hMatch, hInv, hSp, hm,
    fun rc H' ext' ed' m' hle hFk hNew hSp' hEnv' hInv' hOk hm' =>
      hQ rc H' ext' ed' m' hle hFk hNew hSp' hEnv' hInv' (fun hrc0 => ?_) hm'⟩
  obtain ⟨lkenv', hPure, hMatch'⟩ := hOk hrc0
  obtain ⟨F_sl, hCore⟩ := qi_to_liveEnvCore hInv'.1.2.2.2.2.2.1 hEnv' hMatch' hm'
  exact ⟨lkenv', F_sl, hPure, hCore⟩

end

#assert_std3 sfV2Align_envAddQuot_sound_initFalse
#assert_std3 sfV2Align_envAddQuot_sound_uncond

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
