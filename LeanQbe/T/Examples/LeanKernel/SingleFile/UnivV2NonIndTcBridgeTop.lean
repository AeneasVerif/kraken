/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlainSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Non-Inductive TC Bridge — Unified ALL-5 Bridge-Closed Top Hub
(`SingleFile/UnivV2NonIndTcBridgeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Unifies our bridge-closed non-inductive `hAdSound` theorems
(`sfV2Plain_hAdSound_nonInd_bridgeClosed` and `sfV2KissatMv_hAdSound_nonInd_bridgeClosed`) with
MR 198's inductive `hAdSound` theorems (`sfV2Plain_hAdSound_ind_declContains` and
`sfV2KissatMv_hAdSound_ind_declContains`) to export:
1. **`sfV2Plain_hAdSound_all5_bridgeClosed`**: ALL `5` supported declaration kinds (`axDecl`,
   `defnDecl`, `thmDecl`, `quotDecl` for BOTH `quotInit = false/true`, AND `inductDecl`) on
   aligned Plain (`hooks = 0#64`) with **ZERO `v2NonIndTcBridge`** and **ZERO `hDet`**!
2. **`sfV2KissatMv_hAdSound_all5_bridgeClosed`**: ALL `5` supported declaration kinds on REAL
   LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) with **ZERO `v2NonIndTcBridge`**,
   **ZERO `hDet`**, **ZERO `hCb`**, **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**,
   **ZERO `LkMpzAllocClosedOn`**, **ZERO global pin assumptions**, full declaration containment,
   AND live-hook 12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkCps SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Spec.TcEnvMetaCastInv
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpZone
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivMpzBoundLeReach (lkMaskNonTwoZoneObj lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivGEnvIndBase (GEnvIndState)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2TcClearCachesSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem)
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2SimpleIndSoundTop (sfV2IndCanonΓ)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsStage4 UnivV2IndObsCalleesCloseEnv
open UnivV2IndObsFinalCloseBuildMinorStage (V2ObsBuildMinorFieldBridge)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2IndObsStage13SemTop (v2ObsIndStage1Sem v2ObsIndStage3Sem v2ObsIndPreSpec)
open UnivV2IndObsStage13SemZone (sfV2Plain_hAdSound_ind_declContains
  sfV2KissatMv_hAdSound_ind_declContains)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeStore
open UnivV2NonIndTcBridgeHelpers
open UnivV2NonIndTcBridgePlain
open UnivV2NonIndTcBridgePlainSound
open UnivV2NonIndTcBridgeKissat
open UnivV2NonIndTcBridgeKissatWalk
open UnivV2NonIndTcBridgeKissatSound
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgeTop leaked arch imports: {arch.toList}"

public section

/-- **Unified ALL-5-Supported-Decl-Kinds Bridge-Closed Aligned Plain (`hooks = 0#64`) `hAdSound`
(`sfV2Plain_hAdSound_all5_bridgeClosed`):**
eliminates BOTH `v2NonIndTcBridge` AND `hDet` (AND `LkMpzAllocClosedOn`!) from
`sfV2Plain_hAdSound_all5_declContains`, unifying ALL `4` non-inductive declaration kinds
(`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false/true`) AND
`.inductDecl` into a SINGLE theorem over arbitrary `SfSupportedDecl decl`! -/
theorem sfV2Plain_hAdSound_all5_bridgeClosed
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2Plain Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (hopsNe : opsRaw ≠ 0#64)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn 0#64 natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hNonInd : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      LkDeclStd3GateOk H2 ed decl ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            av.toConstantVal.levelParams (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            tv.toConstantVal.levelParams (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            tv.toConstantVal.levelParams (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    (hInd : ∀ lps np tys isU, decl = .inductDecl lps np tys isU →
      (∀ lps' np' lkIt,
        LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
        V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true) ∧
      v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU ∧
      v2ObsIndStage3Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU ∧
      (∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
        (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
        V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
        V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
          (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) ∧
      (∃ F2, (LkLiveHeapInvCore rt H2 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H2 envPtr lkenv ⋆
        SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame ⋆ F2) m3) ∧
      v2ObsIndPreSpec L1Mod L2PlainMod semL2Plain ro rt envPtr stRaw 0#64 ctxRaw opsRaw declPtr
        budSub bud env H2 Roots RoFrame m3)
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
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
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := by decide
    rwa [hEq] at hB128
  cases hD : decl with
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl =>
    have hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU := by
      intro lps np tys isU hEq; rw [hD] at hEq; cases hEq
    obtain ⟨hGate, hLvlB, hCohDecl⟩ := hNonInd hNotInd
    rw [← hD]
    exact sfV2Plain_hAdSound_nonInd_bridgeClosed deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hL1
      hShortNm hGd hΨM hΨA hM0 hA0 hΨtcM hΨ1bLe hB26 addrs hAddrs hΨAd hopsNe hNotInd hGate hRef
      hSup hDecl2 hRootDecl hRootsSub hDeclR hRun hInv3 hOwn3 hmE hNonEmpty hAxOk hLvlB hCohDecl
      hTriad hEnterInv hExitInv hPre3
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np tys isU =>
    obtain ⟨hIndGuard, hS1Sem, hS3Sem, hFieldBr, ⟨F2, hm3⟩, hPreInd⟩ := hInd lps np tys isU hD
    subst hD
    have hDeclR_ind : HeapReach H2 (rcSupp (bagAdd ex rest)) declPtr :=
      heapReach_mono_root (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) declPtr hDeclR
    exact sfV2Plain_hAdSound_ind_declContains deps api hL2Sub ro Ψ_ad hxb hΨm hL1 hL1Ro hB128
      hL1Wf hSemM hSemA hShortNm hGd hΨM hΨA hM0 hA0 S hConst hΨAI hRef hDecl2 hDeclR_ind hRun
      hMpzB hInv3 hIndGuard hS1Sem hS3Sem hFieldBr hm3 hPreInd hPre3

/-- **Unified ALL-5-Supported-Decl-Kinds Bridge-Closed LIVE Kissat Mode-V
(`hooks = blk + 400#64 ≠ 0#64`) `hAdSound` (`sfV2KissatMv_hAdSound_all5_bridgeClosed`):**
eliminates BOTH `v2NonIndTcBridge` AND `hDet` (AND `LkMpzAllocClosedOn`, `hAdRo`, `hΨtcLe`!) from
`sfV2KissatMv_hAdSound_all5_declContains`, unifying ALL `4` non-inductive declaration kinds
(`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false/true`) AND
`.inductDecl` on REAL LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`), paired with live-hook
12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness! -/
theorem sfV2KissatMv_hAdSound_all5_bridgeClosed
    {L1Mod L2PlainMod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (apiMv : SfL2BudgetApi semL2 lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr tc : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (hHooksNe : blk + 400#64 ≠ 0#64) (hopsNe : opsRaw ≠ 0#64)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hTzRoots : ∀ p o, HeapReach H2 Roots p → H2 p = some o → lkMaskNonTwoZoneObj o = o)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc0 : BitVec 64), tc0 ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc0 H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc0 ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc0 H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc0 H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc0 r H_tc Fr lps m2} {us : List Nat},
      tc0 ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc0 H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc0.toNat + tcCap < 2 ^ 64 ∧ ext0 tc0 = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (ed.es ≠ 0#64 → ext0 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc0 tcCap) ⋆
         lkTypeCheckerMem tc0 stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc0 + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64)
    (hNonInd : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      LkDeclStd3GateOk H2 ed decl ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      (∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) ∧
      LkExtFramed rawOuter
        (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra) ∧
      (decl = .quotDecl →
        ∃ F_mv_q : Mem 64 → Prop,
          v2EnvExtSplit ext envPtr ed
            (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
             lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
             lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆
           (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) m3) ∧
      match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            av.toConstantVal.levelParams (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            tv.toConstantVal.levelParams (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            tv.toConstantVal.levelParams (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    (hInd : ∀ lps np tys isU, decl = .inductDecl lps np tys isU →
      (∃ F_mv : Mem 64 → Prop,
        v2ExtFramedSplit ext 0#64 stRaw envPtr ed td
          (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
         lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) m3) ∧
      (∀ lps' np' lkIt,
        LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
        V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true) ∧
      v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU ∧
      v2ObsIndStage3Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU ∧
      (∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
        (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
        V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
        V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
          (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) ∧
      (∃ F2, (LkLiveHeapInvCore rt H2 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H2 envPtr lkenv ⋆
        SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame ⋆ F2) m3) ∧
      v2ObsIndPreSpec L1Mod L2PlainMod semL2Plain ro rt envPtr stRaw (blk + 400#64) ctxRaw opsRaw
        declPtr budSub bud env H2 Roots RoFrame m3)
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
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
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins0 np0 tbl singH rsl0 ev0 csH0 pExec0
            e : BitVec 64} {pes0 : List PinEntryTuple} {mvM0 : UnivModeVBlob}
          {rest0 : Bag} {rawOuter0 : AllocMap} {F_outer0 F_call0 : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps0 : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM0.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM0 H' eE res →
            V2MvKissatCicHitB8 C bud env (fun _ _ _ _ _ _ => False) lkenv v lps0 Δ symIdx
              H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
            H R_c A F_call0 m →
          denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps0 v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps0.length v
            Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call0 m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM0 H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := fun _ _ _ _ _ _ => False)
                  (lkenv := lkenv) (v := v) (lps := lps0) (Δ := Δ)
                  (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps0 v
                  H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps0.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := by decide
    rwa [hEq] at hB128
  have hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = 26 := by decide
    rwa [hEq]
  cases hD : decl with
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl =>
    have hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU := by
      intro lps np tys isU hEq; rw [hD] at hEq; cases hEq
    obtain ⟨hGate, hLvlB, hRawBase, hFrOuterNoSlack, hEdAtM_quot, hCohDecl⟩ := hNonInd hNotInd
    rw [← hD]
    exact sfV2KissatMv_hAdSound_nonInd_bridgeClosed deps apiMv hL2Sub (Frame := Frame) (C := C)
      (symIdx := symIdx) Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
      hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal
      hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB26
      addrs hAddrs hΨAd hHooksNe hopsNe hNotInd hGate hEnvEd hRef hEdBag hRawBase hFrOuterNoSlack
      hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hTzRoots hEdAtM hEdAtM_quot hRun hInv3 hOwn3
      hmE hNonEmpty hOk0Ax hLvlB hCohDecl hTriad hEnterInv hExitInv hCfgOf hPre3
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np tys isU =>
    obtain ⟨⟨F_mv, hSp, hmRun⟩, hIndGuard, hS1Sem, hS3Sem, hFieldBr, ⟨F2, hm3⟩, hPreInd⟩ :=
      hInd lps np tys isU hD
    subst hD
    let depsPlain : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain :=
      { hL1Wf := deps.hL1Wf
        hL2PlainNames := deps.hL2PlainNames
        hL2Names := deps.hL2PlainNames
        hAllNodup := deps.hAllNodup
        hSemPlainMono := deps.hSemPlainMono
        hSemPlainXMono := deps.hSemPlainXMono
        hSemMono := deps.hSemPlainMono
        hSemXMono := deps.hSemPlainXMono }
    have hctxNe : ctxRaw ≠ 0#64 := hRun.1
    have hrtNe : rt ≠ 0#64 := hRun.2.2.1
    have herrNe : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 :=
      hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTcTd : v2AlignTcInv (H2, ext) stRaw envPtr td :=
      ⟨hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hV2_ind : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag R_env)) :=
      v2HeapInv_weaken (fun q => by
        have := hEdBag q; dsimp only [bagAdd, rcFull] at *; omega)
        hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact sfV2KissatMv_hAdSound_ind_declContains depsPlain apiPlain apiMv hL2Sub (C := C)
      (symIdx := symIdx) Ψ_in Ψ_tc ro Ψ_ad Γbase hxb hΨm hL1 hL1Ro hB128 hB_cb hL1Wf hSemM hSemA
      hΨtcM hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
      hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hShortNm hGd
      hΨM hΨA hM0 hA0 S hConst hΨAI hrtNe hctxNe herrNe hHooksNe hRecAr hEnvEd hTcTd hRef hDecl2
      hDeclR hV2_ind hSp hmRun hMpzB hInv3 hmE hCfgOf hIndGuard hS1Sem hS3Sem hFieldBr hm3 hPreInd
      hPre3

end

#assert_std3 sfV2Plain_hAdSound_all5_bridgeClosed
#assert_std3 sfV2KissatMv_hAdSound_all5_bridgeClosed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeTop
