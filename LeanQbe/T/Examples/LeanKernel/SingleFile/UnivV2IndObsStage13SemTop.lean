/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound
public import Kraken.Separation
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1/3 Semantic Close — Unified All-5 `hAdSound` Capstone & `0`-Hyp Witness
(`SingleFile/UnivV2IndObsStage13SemTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Shared Semantic Predicates (`v2NonIndTcBridge`, `v2ObsIndStage1Sem`, `v2ObsIndStage3Sem`,
   `v2ObsIndPreSpec`):**
   factor the 4-adapter non-inductive callback bridge (`hooks = 0#64` Plain and
   `hooks = blk + 400#64 ≠ 0#64` Live Mode-V), the Stage-1/Stage-3 inductive semantic premises,
   and the `v2AdAddInductiveSpec` extraction precondition cleanly across Plain and Live Mode-V.
2. **Unified ALL-5-Supported-Decl-Kinds Aligned Plain `hAdSound` with Declaration Containment
   (`sfV2Plain_hAdSound_all5_declContains`):**
   unifies `sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp` (`axDecl`, `defnDecl`, `thmDecl`,
   AND `quotDecl` for BOTH `quotInit = false` AND `quotInit = true`, ZERO `hQuotInitFalse`) with
   `sfV2Plain_hAdSound_ind_declContains` (`.inductDecl` via
   `v2Obs_ad_add_inductive_extract_fullyClosed_declContains` +
   `sfV2Capstone_indExtract_to_wfStd3_declContains` + `sfV2Align_addDecl_ind_sound_declContains`)
   into a single ALL-5-SUPPORTED-DECL-KINDS theorem on concrete aligned Plain two-zone state
   (`hooks = 0#64`) delivering `LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`.
3. **Unified ALL-5-Supported-Decl-Kinds Aligned LIVE Kissat Mode-V `hAdSound` with Declaration
   Containment (`sfV2KissatMv_hAdSound_all5_declContains`):**
   unifies `sfV2KissatMv_hAdSound_nonInd_discharged` (`axDecl`, `defnDecl`, `thmDecl`, AND
   `quotDecl` for BOTH `quotInit = false` AND `quotInit = true`) with
   `sfV2KissatMv_hAdSound_ind_declContains` (`.inductDecl`) on concrete aligned LIVE Kissat
   Mode-V two-zone state (`hooks = blk + 400#64 ≠ 0#64` — NO `hooks = 0#64` shortcut!), paired
   with live-hook 12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness, ZERO `hCb`, ZERO
   `hJitExec`, ZERO `hQuotInitFalse`, ZERO global pin assumptions, and full declaration
   containment (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`).
4. **Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Master Witness
   (`lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness`, `raw` & `Meta.whnf` `isForall = false`,
   `#assert_std3`):**
   constructively exercises `v2Obs_tcCastMeta_of_gEnvIndState`,
   `v2Obs_tcCastMeta_stage3_of_gEnvIndState`, `v2Obs_okInd1_nonempty`/`v2Obs_okInd1_pos`,
   `v2Obs_noStructProj`/`v2Obs_noStructProj_setConst_ax`, `v2Obs_trExprCohSub_of_noStructProj`,
   `v2Obs_trExprS_det_of_noStructProj`, `v2Obs_ctorParamAlign_nil`, `v2Obs_vLevel_wf0_equiv_ofNat`,
   `v2Obs_tyEquiv_mono`, `v2Obs_dummyLvl_mono`, `v2Obs_lctxFvarOk_empty`,
   `v2Obs_lctxFvarOk_mkLocalFor_of_canon` on real compiled `sfV2IndCanonPreEnv`,
   `vEnvContainsDecl_induct_of_addInduct` on BOTH `False` and `True`, and `SfSupportedDecl`
   across ALL `5` supported declaration kinds (`0` hypotheses!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode KissatWitness
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeWitnessBase
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpZone (sfOpsLkHeapDenFramedZone)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundScc
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2AccelSoundTop (SfV2AdOpsRoMatch)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase UnivV2IndObsStage4
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat)
open UnivV2IndObsCalleesCloseEnv
open UnivV2IndObsFinalCloseBuildMinorStage (V2ObsBuildMinorFieldBridge)
open UnivV2IndObsFinalCloseTcBridge
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2QuotAndNonIndSoundDeclContains
  (LkEnvContainsDecl VEnvContainsDecl vEnvContainsDecl_induct_of_addInduct)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt)
open UnivV2KissatMvNonIndQuotInit (sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp)
open UnivV2KissatMvNonIndSound (sfV2KissatMv_hAdSound_nonInd_discharged)
open UnivV2IndObsStage13SemTc
open UnivV2IndObsStage13SemProps
open UnivV2IndObsStage13SemZone
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsStage13SemTop leaked arch imports: {arch.toList}"

/-! ## 1. Shared Semantic Predicates (Plain `hooks = 0#64` & Live Mode-V `hooks ≠ 0#64`) -/

public section

/-- **Shared 4-Adapter Non-Inductive TC Callback Bridge (`v2NonIndTcBridge`):**
packages the `checkFn`, `ensureSortFn`, `isPropFn`, and `isDefEqFn` soundness bridges over
`sfOpsLkHeapDenFramedZone` for an arbitrary hook pointer `hooks` (`0#64` Plain or
`blk + 400#64 ≠ 0#64` Live Mode-V). -/
@[expose] def v2NonIndTcBridge {Frame : Type}
    (Ψ_tc Ψ_ad : CodeSpecEnv)
    (rt envPtr stRaw hooks ctxRaw opsRaw tc : BitVec 64)
    (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (okVal : List Nat → Prop)
    (H2 : LkHeapMap) (decl : LkDecl) (Roots : BitVec 64 → Prop) (RoFrame : Mem 64 → Prop)
    (addrs : LkTcCallbackAddrs)
    (invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) :
    Prop :=
  let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
    (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
      RoFrame)
    [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
  (∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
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
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty eE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
            "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpsPtr, ()) m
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
              den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)) ∧
  (∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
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
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
            "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m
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
              den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)) ∧
  (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
    den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
    Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k,
      (∀ us, us.length = lps.length → okVal us →
        k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tyE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
            "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m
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
          (fun _ _ _ _ => False)) ∧
  (∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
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
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
            "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m
            (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            Q (r, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              (∀ us, us.length = lps.length → okVal us →
                P (fun i => us.getD i 0) (1#32, ()) m1) ∧
              den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False))

/-- **Shared Stage-1 Inductive Semantic Premise (`v2ObsIndStage1Sem`):**
Stage-1 `TcLower*InvH`, `TrExprCohSub`, `lctxOk`, `lk_v2_ind_mk_local_for`, alloc/free TC bridge,
`LkExprLevelsBound`, and `1 ≤ us.getD i 0` for `.inductDecl lps np tys isU`. -/
@[expose] def v2ObsIndStage1Sem (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt : BitVec 64) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool) : Prop :=
  ∀ (lps' : List LkName) (lkIt : LkInductiveType),
    (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
    ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop) (stRaw0 : BitVec 64)
      (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
        Mem 64 → Prop)
      (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
      (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
      (∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        ∀ tc0 : BitVec 64,
          TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            okV rt 0#64 stRaw0 tc0 (invH v tc0) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            okV rt 0#64 stRaw0 tc0 (invH v tc0) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            okV rt 0#64 stRaw0 tc0 (invH v tc0) (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
      (∀ us, us.length = lps'.length → okInd us →
        ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps'
          (fun i => us.getD i 0) Δ e) ∧
      (∀ H, lctxOk H [] 1#64 .empty) ∧
      (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
        lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
      (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
        st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
        LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
        LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
        HeapReach H (rcSupp R) piExpr →
        v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
        LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
        v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
          (fun fv m' => fv ≠ 0#64 →
            ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
              LiveLctxChainMemSafe H' lctxN' lh' →
              (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                cell64 (st + 168#64) lh' ⋆ R') m') →
              vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
      (∀ {st envRaw1 stRaw1 lh ln tc0 H ext0 ed0 lctxN Δ F m1},
        tc0 ≠ 0#64 → lctxOk H lctxN lh Δ →
        v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc0 H ext0 ed0 F m1 →
        ∀ us, us.length = lps'.length → okInd us →
          ∃ Fr, invH (fun i => us.getD i 0) tc0 H Fr Δ lps' 128 m1) ∧
      (∀ {st tc0 r us H_tc Fr Δ m2},
        tc0 ≠ 0#64 → us.length = lps'.length → okInd us →
        invH (fun i => us.getD i 0) tc0 H_tc Fr Δ lps' 128 m2 →
        v2ObsTcFreePreMem st rt tc0 r H_tc m2) ∧
      (∀ us, us.length = lps'.length → okInd us →
        LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt.type) ∧
      (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0)

/-- **Shared Stage-3 Inductive Semantic Premise (`v2ObsIndStage3Sem`):**
Stage-3 temporary-environment `TcLower*InvH`, `TrExprCohSub`, `lctxOkInd`, WHNF positivity
preservation, non-literal/projection/hook guards, `V2IndObsCtorParamAlign`, and level bounds for
`.inductDecl lps np tys isU`. -/
@[expose] def v2ObsIndStage3Sem (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt : BitVec 64) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool) : Prop :=
  ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
      (resLvl : VLevel) (okInd : List Nat → Prop)
      (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
    (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
    v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
    v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB →
    isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
    TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
    (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0) →
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let budInd := addIndTypesBudget budSub vd0 okInd
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩)
    (∃ (Frame : Type) (okV : List LkName → Prop) (stRawInd : BitVec 64)
      (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
        Mem 64 → Prop)
      (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
      (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
      (∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        ∀ tc0 : BitVec 64,
          TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            v okV rt 0#64 stRawInd tc0 (invHInd v tc0) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            v okV rt 0#64 stRawInd tc0 (invHInd v tc0) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
            lkenvTmp v okV rt 0#64 stRawInd tc0 (invHInd v tc0)
            (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
      (∀ us, us.length = lps'.length → okInd us →
        ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
          lps' (fun i => us.getD i 0) Δ e) ∧
      (∀ H, lctxOkInd H [] 1#64 .empty) ∧
      (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
        lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ) ∧
      (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
        st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
        LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
        LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
        HeapReach H (rcSupp R) piExpr →
        v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
        LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
        v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
          (fun fv m' => fv ≠ 0#64 →
            ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
              LiveLctxChainMemSafe H' lctxN' lh' →
              (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                cell64 (st + 168#64) lh' ⋆ R') m') →
              vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
      (∀ {st envRaw1 stRaw1 lh ln tc0 H ext0 ed0 lctxN Δ F m1},
        tc0 ≠ 0#64 → lctxOkInd H lctxN lh Δ →
        v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc0 H ext0 ed0 F m1 →
        ∀ us, us.length = lps'.length → okInd us →
          ∃ Fr, invHInd (fun i => us.getD i 0) tc0 H Fr Δ lps' 128 m1) ∧
      (∀ {st tc0 r us H_tc Fr Δ m2},
        tc0 ≠ 0#64 → us.length = lps'.length → okInd us →
        invHInd (fun i => us.getD i 0) tc0 H_tc Fr Δ lps' 128 m2 →
        v2ObsTcFreePreMem st rt tc0 r H_tc m2) ∧
      (∀ {Δ e v1 v2}, TrExprS envInd lkenvTmp lps' Δ e v1 →
        TrExprS envInd lkenvTmp lps' Δ e v2 → v1 = v2) ∧
      (∀ {Δ curE curV curFi},
        TrExprS envInd lkenvTmp lps' Δ curE curV →
        v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
        ∀ {st envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m cur},
          v2IndTcPre st rt 0#64 envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m →
          LiveExprIn H cur curE →
          HeapReach H (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) rest0))) cur →
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
            (st, cur, ()) m
            (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
              v2IndTcPost st rt 0#64 envRaw1 stRaw1 lh ln w.1 te1 H H1 ext0 ext1 ed0 td1 lctxN
                rest0 F m1 →
              LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps' Δ wE wV →
              vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
            (fun _ _ _ _ => False)) ∧
      (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
       lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
       lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
       lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
      (∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS envInd lkenvTmp lps' Δ' e e' → vd0.hasIndOcc e' = false →
        TrProj envInd lkenvTmp lps'.length Δ'.toVCtx sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false) ∧
      (∀ {H lctxN lh Δpar},
        LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
        (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
        lctxOkInd H lctxN lh Δpar) ∧
      (∀ c ∈ lkIt.ctors,
        (∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' (fun i => us.getD i 0) c.type) ∧
        (∀ Δ e, lkExprLC e →
          (∀ us, us.length = lps'.length → okInd us →
            ∃ e' T, TrExprS envInd lkenvTmp lps' Δ e e' ∧
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length
                (fun i => us.getD i 0) Δ.toVCtx e' T) →
          ∀ us, us.length = lps'.length → okInd us →
            TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              lps' (fun i => us.getD i 0) Δ true e)) ∧
      (∀ (vCtors : List VInductCtor),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      V2IndObsCtorParamAlign env lkenv lps' lkIt params indices resLvl isKB hasLEB ∧
      (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
    (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
    (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps'.length → ls2.length = lps'.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
    (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
      v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps' lkIt
        params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
      ∀ us, us.length = lps'.length → okInd us →
        ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
    (isRecB = false →
      (∀ us, us.length = lps'.length → okInd us →
        lps' = [] ∨
        (VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0) [] params ∧
         VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0)
           params.reverse indices)) ∧
      ∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        ∀ ls1 : List VLevel, ls1.length = lps'.length → (∀ l ∈ ls1, l.WF lps'.length) →
          okInd (ls1.map (VLevel.eval v)) →
          (resLvl.inst ls1).eval v = 0 ∨
          ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
           (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v))))

/-- **Shared `.inductDecl` Extraction Precondition (`v2ObsIndPreSpec`):**
`v2AdAddInductiveSpec` precondition connecting `lk_sf_v2_ad_add_inductive` to `SfLiveEnvCore`
and `SfScratchOwned` over `SfDeclStepExtFrame` for arbitrary `hooks` (`0#64` Plain or
`blk + 400#64 ≠ 0#64` Live Mode-V). -/
@[expose] def v2ObsIndPreSpec (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt envPtr stRaw hooks ctxRaw opsRaw declPtr : BitVec 64)
    (budSub bud : VBudget) (env : Spec.VEnv) (H2 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (RoFrame : Mem 64 → Prop) (m3 : Mem 64) : Prop :=
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
    (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) m3
    (fun (rc, ()) m4 =>
      ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
        (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
        (rc = 0#32 → eb = 0#32 →
          ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
            ((vd.largeElim = true → vd.CanLargeElim) ∧
             (vd.CanLargeElim → vd.largeElim = true)) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
    (fun _ _ _ _ => False)

/-! ## 2. Unified ALL-5-Supported-Decl-Kinds Aligned Plain `hAdSound` (`hooks = 0#64`) -/

/-- **Unified ALL-5-Supported-Decl-Kinds Aligned Plain (`hooks = 0#64`) `hAdSound` with
Declaration Containment (`sfV2Plain_hAdSound_all5_declContains`):**
unifies ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl`
for BOTH `quotInit = false` AND `quotInit = true` via
`sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp`, ZERO `hQuotInitFalse`) AND `.inductDecl`
(via `sfV2Plain_hAdSound_ind_declContains`) into a SINGLE theorem over arbitrary
`SfSupportedDecl decl`, delivering `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `env.LE env'`,
AND full declaration containment (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`)! -/
theorem sfV2Plain_hAdSound_all5_declContains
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
    (hΨTcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨTcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain sfBotCodeSpec ro))
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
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
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hNonInd : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      LkDeclStd3GateOk H2 ed decl ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      v2NonIndTcBridge Ψ_tc Ψ_ad rt envPtr stRaw 0#64 ctxRaw opsRaw tc bud lkenv env okVal H2
        decl Roots RoFrame addrs invH)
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
  have hB_cic : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := by decide
    rwa [hEq] at hB128
  have hB_safe : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = sfTcSoundBudgetC 0 := by decide
    rwa [hEq]
  cases hD : decl with
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl =>
    have hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU := by
      intro lps np tys isU hEq; rw [hD] at hEq; cases hEq
    obtain ⟨hGate, hLvlB, hChkCb, hEsCb, hIpCb, hDeCb⟩ := hNonInd hNotInd
    rw [← hD]
    exact sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad
      hnd hxb hΨm hL1 hL1Ro hShortNm hGd hΨM hΨA hM0 hA0 hΨTcM hΨTcLe hB_cic hB_safe addrs
      hAddrs hAdRo hΨAd hopsNe hNotInd hGate hRef hSup hDecl2 hRootDecl hRootsSub hDeclR hRun
      hMpzCl hInv3 hOwn3 hmE hNonEmpty hAxOk hLvlB hDet hCfgOf hChkCb hEsCb hIpCb hDeCb hPre3
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np tys isU =>
    obtain ⟨hIndGuard, hS1Sem, hS3Sem, hFieldBr, ⟨F2, hm3⟩, hPreInd⟩ := hInd lps np tys isU hD
    subst hD
    have hDeclR_ind : HeapReach H2 (rcSupp (bagAdd ex rest)) declPtr :=
      heapReach_mono_root (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) declPtr hDeclR
    exact sfV2Plain_hAdSound_ind_declContains deps api hL2Sub ro Ψ_ad hxb hΨm hL1 hL1Ro hB128
      hL1Wf hSemM hSemA hShortNm hGd hΨM hΨA hM0 hA0 S hConst hΨAI hRef hDecl2 hDeclR_ind hRun
      hMpzB hInv3 hIndGuard hS1Sem hS3Sem hFieldBr hm3 hPreInd hPre3

/-! ## 3. Unified ALL-5-Supported-Decl-Kinds Aligned LIVE Kissat Mode-V `hAdSound`
  (`hooks = blk + 400#64 ≠ 0#64`) -/

/-- **Unified ALL-5-Supported-Decl-Kinds Aligned LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`)
`hAdSound` with Declaration Containment & Live 12-Pin `mv_kissat_cic` Dispatch
(`sfV2KissatMv_hAdSound_all5_declContains`):**
unifies ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl`
for BOTH `quotInit = false` AND `quotInit = true` via `sfV2KissatMv_hAdSound_nonInd_discharged`)
AND `.inductDecl` (via `sfV2KissatMv_hAdSound_ind_declContains`) on concrete aligned LIVE Kissat
Mode-V two-zone state (`hooks = blk + 400#64 ≠ 0#64` — NO `hooks = 0#64` shortcut!) with ZERO
`hCb`, ZERO `hJitExec`, ZERO `hQuotInitFalse`, ZERO global pin assumptions, full declaration
containment (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`), AND live-hook 12-pin
`mv_kissat_cic` `lk_tc_accel_dispatch` soundness! -/
theorem sfV2KissatMv_hAdSound_all5_declContains
    {L1Mod L2PlainMod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (apiMv : SfL2BudgetApi semL2 lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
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
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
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
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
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
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64) (hpDENe : pDE ≠ 0#64)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hNonInd : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      LkDeclStd3GateOk H2 ed decl ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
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
      v2NonIndTcBridge Ψ_tc Ψ_ad rt envPtr stRaw (blk + 400#64) ctxRaw opsRaw tc bud lkenv env
        okVal H2 decl Roots RoFrame addrs invH)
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
    -- 1. ALL-5-SUPPORTED-DECL-KINDS `lk_env_add_decl` soundness + decl containment over LIVE
    --    Mode-V `hooks = blk + 400#64 ≠ 0#64`:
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
    -- 2. Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
    --    `lk_tc_accel_dispatch` soundness for every `v`:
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
    obtain ⟨hGate, hLvlB, hEdAtM_quot, hBridge⟩ := hNonInd hNotInd
    rw [← hD]
    exact sfV2KissatMv_hAdSound_nonInd_discharged deps apiMv hL2Sub (Frame := Frame) (C := C)
      (symIdx := symIdx) Ψexec Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hxb hΨm hL1 hL1Ro hΨtcM hΨtcLe
      hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
      hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB26 hB_cb
      hShortNm hGd hΨM hΨA hM0 hA0 addrs hAddrs hAdRo hΨAd hHooksNe hopsNe hpChkNe hpESNe hpDENe
      hNotInd hGate hEnvEd hRef hEdBag hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hEdAtM
      hEdAtM_quot hRun hMpzCl hInv3 hOwn3 hOk0Ax hLvlB hmE hNonEmpty hDet hCfgOf hBridge hPre3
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
      hDeclR hV2_ind hSp hmRun hMpzB hInv3 hmE
      (fun v => by
        obtain ⟨cfg, hTc, hRt, hHk, _, _, _⟩ := hCfgOf v
        exact ⟨cfg, hTc, hRt, hHk⟩)
      hIndGuard hS1Sem hS3Sem hFieldBr hm3 hPreInd hPre3

end

/-! ## 4. Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Master Witness -/

private theorem top_wit_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem top_wit_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty) ih
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp⟩

private theorem top_wit_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem top_wit_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (top_wit_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem top_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := top_wit_semAt_mono
  hbmono := top_wit_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem top_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem top_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [top_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact top_wit_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem top_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem top_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) top_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) top_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [top_wit_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, top_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => top_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      top_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := top_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := top_wit_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := top_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := top_wit_semAt_xMono Γ₀ hX _

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
`<= std3`) Stage-1/3 Semantic Close Master Witness
(`lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness`):**
genuinely exercises our newly proved theorems across `UnivV2IndObsStage13SemTc`,
`UnivV2IndObsStage13SemProps`, `UnivV2IndObsStage13SemZone`, and `UnivV2IndObsStage13SemTop`
with ZERO hypotheses:
1. Direct `TcCastMeta` discharge on `VEnv.empty` via `v2Obs_tcCastMeta_of_gEnvIndState`,
2. Stage-3 `TcCastMeta` discharge on `False` temporary environment via
   `v2Obs_tcCastMeta_stage3_of_gEnvIndState`,
3. `v2Obs_okInd1_nonempty []` ∧ `v2Obs_okInd1_pos []`,
4. `v2Obs_noStructProj` on `{}` + Stage-3 `.axInfo` preservation via
   `v2Obs_noStructProj_setConst_ax`,
5. `TrExprCohSub` & `TrExprS` determinism on `{}` via `v2Obs_trExprCohSub_of_noStructProj` and
   `v2Obs_trExprS_det_of_noStructProj`,
6. `V2IndObsCtorParamAlign`, `v2Obs_vLevel_wf0_equiv_ofNat`, `v2Obs_tyEquiv_mono`,
   `v2Obs_dummyLvl_mono`, and `v2Obs_lctxFvarOk_empty`,
7. Compiled `lk_v2_ind_mk_local_for` freshness + `v2ObsLctxFvarOk` preservation on real compiled
   `sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` via
   `v2Obs_lctxFvarOk_mkLocalFor_of_canon`,
8. `VEnvContainsDecl` on BOTH `False` (`0` ctors) AND `True` (`1` real ctor `True.intro`) via
   `vEnvContainsDecl_induct_of_addInduct`, AND
9. `SfSupportedDecl` inhabited across ALL `5` supported declaration kinds (`axDecl`, `defnDecl`,
   `thmDecl`, `quotDecl`, `inductDecl`)! -/
theorem lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let falseNm : LkName := .anonymous
    let trueNm : LkName := .str .anonymous "True".toUTF8.toList
    let introNm : LkName := .str trueNm "intro".toUTF8.toList
    let falseLkIt : LkInductiveType :=
      ⟨falseNm, .sort .zero, [], false, false, false, false, true⟩
    let trueLkIt : LkInductiveType :=
      ⟨trueNm, .sort .zero, [⟨introNm, .const trueNm []⟩], false, true, false, false, true⟩
    let vdFalse : VInductDecl :=
      { uvars := 0, params := [], types := [⟨lkNameToVName falseNm, [], []⟩], level := .zero
      , largeElim := true, isK := false }
    let vdTrue : VInductDecl :=
      { uvars := 0, params := [],
        types := [⟨lkNameToVName trueNm, [], [⟨lkNameToVName introNm, [], [], []⟩]⟩],
        level := .zero, largeElim := true, isK := true }
    let lkenvTmp := ({} : LkEnv).setConst (.axInfo ⟨⟨falseNm, [], .sort .zero⟩, false⟩)
    -- 1. Direct Stage-1 & Stage-3 `TcCastMeta` from `GEnvIndState`:
    TcCastMeta (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) ∧
    TcCastMeta (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vdFalse (v2Obs_okInd1 []))
      (vdFalse.addIndTypes Spec.VEnv.empty) (fun _ _ _ _ _ _ => False) lkenvTmp ∧
    -- 2. Stage-1/3 discharged semantic bridges (`okInd1`, `noStructProj`, `TrExprCohSub`, det):
    (∃ us0, us0.length = ([] : List LkName).length ∧ v2Obs_okInd1 [] us0) ∧
    (∀ us, us.length = ([falseNm] : List LkName).length → v2Obs_okInd1 [falseNm] us →
      ∀ i < ([falseNm] : List LkName).length, 1 ≤ us.getD i 0) ∧
    v2Obs_noStructProj ({} : LkEnv) ∧
    v2Obs_noStructProj lkenvTmp ∧
    (∀ Δ e, TrExprCohSub (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] (fun _ => 0) Δ e) ∧
    (∀ Δ e v1 v2, TrExprS Spec.VEnv.empty ({} : LkEnv) [] Δ e v1 →
      TrExprS Spec.VEnv.empty ({} : LkEnv) [] Δ e v2 → v1 = v2) ∧
    -- 3. `CtorParamAlign`, `vLevel_wf0`, `tyEquiv_mono`, `dummyLvl_mono`, `lctxFvarOk_empty`:
    V2IndObsCtorParamAlign Spec.VEnv.empty ({} : LkEnv) [] falseLkIt [] [] .zero false true ∧
    VLevel.Equiv (.succ .zero) (v2Obs_vLevelOfNat ((VLevel.succ .zero).eval (fun _ => 0))) ∧
    (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = 0 → ls2.length = 0 →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → v2Obs_okInd1 [] (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty U' v' []
          ((VExpr.foralls ([] ++ []) (.sort .zero)).instL ls1)
          ((VExpr.foralls ([] ++ []) (.sort .zero)).instL ls2) (.sort u)) ∧
    (∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      let v := fun i => us.getD i 0
      ∀ ls1 : List VLevel, ls1.length = 0 → (∀ l ∈ ls1, l.WF 0) →
        v2Obs_okInd1 [] (ls1.map (VLevel.eval v)) →
        ((VLevel.succ .zero).inst ls1).eval v = 0 ∨
        (((VLevel.succ .zero).inst ls1).eval v + 1 ≤ 8 ∧
         ((VLevel.succ .zero).inst ls1).Equiv
           (v2Obs_vLevelOfNat (((VLevel.succ .zero).inst ls1).eval v)))) ∧
    (∀ H, v2ObsLctxFvarOk H [] 1#64 .empty) ∧
    -- 4. Compiled `lk_v2_ind_mk_local_for` freshness + `v2ObsLctxFvarOk` on real compiled `Γpre`:
    (∀ {st piExpr lh ln ngPfx ngIdx : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
        {R : Bag} {lctxN : List (BitVec 64)} {pfxNm un : LkName} {domE bdE : LkExpr}
        {bi : LkBinderInfo} {Δ : VLCtx} {A : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat < 0xFFFFFFFF →
      v2ObsLctxFvarOk H lctxN lh Δ →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
      HeapReach H (rcSupp R) piExpr →
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
      LkExtFramed ext (cell64 st witRt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆ cell64 st witRt ⋆
        sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
      v2Call1 Γpre "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
        (fun fv m' => fv ≠ 0#64 →
          ∃ (H' : LkHeapMap) (lh' : BitVec 64) (lctxN' : List (BitVec 64)) (fid : LkName),
            LiveExprIn H' fv (.fvar fid) ∧
            vLCtxFreshFVar Δ fid ∧
            v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A) ∧
            ∃ R', (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆
              cell64 (st + 168#64) lh' ⋆ R') m') m) ∧
    -- 5. Declaration containment on BOTH `False` (0 ctors) AND `True` (1 real ctor `True.intro`):
    VEnvContainsDecl (vdFalse.addInduct Spec.VEnv.empty) (.inductDecl [] 0 [falseLkIt] false) ∧
    VEnvContainsDecl (vdTrue.addInduct Spec.VEnv.empty) (.inductDecl [] 0 [trueLkIt] false) ∧
    -- 6. ALL 5 supported declaration kinds inhabited (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`,
    --    `inductDecl`):
    (SfSupportedDecl (.axDecl ⟨⟨falseNm, [], .sort .zero⟩, false⟩) ∧
     SfSupportedDecl (.defnDecl
       ⟨⟨falseNm, [], .sort (.succ .zero)⟩, .sort .zero, .opaqueHint, .safeDef, [falseNm]⟩) ∧
     SfSupportedDecl (.thmDecl ⟨⟨falseNm, [], .sort (.succ .zero)⟩, .sort .zero, [falseNm]⟩) ∧
     SfSupportedDecl .quotDecl ∧
     SfSupportedDecl (.inductDecl [] 0 [falseLkIt] false)) := by
  have hS : GEnvIndState boundedHierarchy8 VBudget.empty Spec.VEnv.empty :=
    gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hConst : DefEqsConstInvB VBudget.empty Spec.VEnv.empty := fun _ _ h => nomatch h
  have hFresh : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNoSP : v2Obs_noStructProj ({} : LkEnv) := fun _ _ h => by simp [LkEnv.find?] at h
  have h1False : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) []
      ⟨.anonymous, .sort .zero, [], false, false, false, false, true⟩
      [] [] .zero (v2Obs_okInd1 []) := by
    refine ⟨v2Obs_okInd1_nonempty [], trivial, by simp [LkEnv.find?], by simp [LkEnv.find?],
      ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  refine ⟨v2Obs_tcCastMeta_of_gEnvIndState hS hConst,
    v2Obs_tcCastMeta_stage3_of_gEnvIndState (isKB := false) (hasLEB := true) hS hConst hFresh
      h1False,
    v2Obs_okInd1_nonempty [],
    v2Obs_okInd1_pos [.anonymous],
    hNoSP,
    v2Obs_noStructProj_setConst_ax hNoSP,
    fun Δ e => v2Obs_trExprCohSub_of_noStructProj hNoSP Δ e,
    fun _ _ _ _ h1 h2 => v2Obs_trExprS_det_of_noStructProj hNoSP h1 h2,
    v2Obs_ctorParamAlign_nil _ _ _ _ _ _ _ _,
    v2Obs_vLevel_wf0_equiv_ofNat (l := .succ .zero) trivial,
    fun hl1 hl2 hw1 hw2 heq hok =>
      v2Obs_tyEquiv_mono h1False (fun _ _ _ => by simp [VLevel.eval]) hl1 hl2 hw1 hw2 heq hok,
    (v2Obs_dummyLvl_mono (budSub := VBudget.empty) (env := Spec.VEnv.empty) (params := [])
      (indices := []) (resLvl := .succ .zero) (okInd := v2Obs_okInd1 []) trivial
      (fun _ _ _ => by simp [VLevel.eval])).2,
    v2Obs_lctxFvarOk_empty,
    fun h168 h192 hng hOk hFrAt hNd hPfx hPi hPiR hInv hFr hm =>
      v2Obs_lctxFvarOk_mkLocalFor_of_canon top_wit_deps top_wit_api top_wit_l2Sub witV2Ro hL1Le
        hB128 h168 h192 hng hOk hFrAt hNd hPfx hPi hPiR hInv hFr hm,
    vEnvContainsDecl_induct_of_addInduct (fun it hit => by
      rcases List.mem_singleton.mp hit with rfl
      exact ⟨_, List.mem_singleton.mpr rfl, rfl, fun _ hc => nomatch hc⟩),
    vEnvContainsDecl_induct_of_addInduct (fun it hit => by
      rcases List.mem_singleton.mp hit with rfl
      refine ⟨_, List.mem_singleton.mpr rfl, rfl, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl
      exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩),
    ⟨trivial, trivial, trivial, trivial, trivial⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness
    | throwError "lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness missing"
  if ci.type.isForall then
    throwError "lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness must not be a raw forall"
  let whnfTy ← Lean.Elab.Command.liftTermElabM (Lean.Meta.whnf ci.type)
  if whnfTy.isForall then
    throwError "lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness must not be forall under whnf"

#assert_std3 v2NonIndTcBridge
#assert_std3 v2ObsIndStage1Sem
#assert_std3 v2ObsIndStage3Sem
#assert_std3 v2ObsIndPreSpec
#assert_std3 sfV2Plain_hAdSound_all5_declContains
#assert_std3 sfV2KissatMv_hAdSound_all5_declContains
#assert_std3 lk_sf_v2_ind_obs_stage13_sem_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTop
