/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Real-Binary Bridge-Closed Non-Inductive & ALL-5 `hAdSound` Test
(`Lk4fSfV2NonIndBridgeClosedX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and
compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` on the exported `0`-hypothesis witness!

Instantiates ALL `4` bridge-closed theorems directly on the **REAL compiled `1,345`-function,
`670 KB`, `8 MiB`-stack x86-64 binary `lkSfV2KissatX64Img`** (`lkSfV2X64CanonDeps`,
`lkSfV2X64PlainCanonDeps`, `lkSfV2TcX64BudgetApi`, `lkSfV2TcX64PlainBudgetApi` — **ZERO `hB`,
ZERO `v2NonIndTcBridge`, ZERO `hDet`, ZERO `hCb`, ZERO `hJitExec`, ZERO `hQuotInitFalse`, ZERO
`LkMpzAllocClosedOn`, ZERO global pin assumptions, REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**):
1. **`lkSfV2X64_kissatMv_hAdSound_nonInd_bridgeClosed`**: REAL LIVE-HOOK
   (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat non-inductive `hAdSound` across ALL `4`
   non-inductive kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false`
   AND `true`), full declaration containment, AND live 12-pin `mv_kissat_cic` dispatch soundness!
2. **`lkSfV2X64_kissatMv_hAdSound_all5_bridgeClosed`**: REAL LIVE-HOOK
   (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat unified ALL-5-supported-decl-kinds `hAdSound`
   (eliminating `v2NonIndTcBridge` & `hDet` from MR 198!), full declaration containment, AND live
   12-pin `mv_kissat_cic` dispatch soundness!
3. **`lkSfV2X64_plain_hAdSound_nonInd_bridgeClosed`**: Plain-mode (`hooks = 0#64`) non-inductive
   `hAdSound` across ALL `4` non-inductive kinds (`0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hB`)!
4. **`lkSfV2X64_plain_hAdSound_all5_bridgeClosed`**: Plain-mode (`hooks = 0#64`) unified ALL-5
   `hAdSound` (`0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hB`)!
5. **`lkSfV2NonIndBridgeClosedX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   compile-time `#eval`-verified `0`-hypothesis constructive witness genuinely exercising our
   newly discharged bridge theorems (`sfV2AdTcEnv_has_4adapters_cic_M0_fl128` on real
   `lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi` at live `lkSfV2AccelCodeSpec` AND Plain
   `lkSfV2X64PlainCanonDeps` + `lkSfV2TcX64PlainBudgetApi`) together with real compiled
   `lkSfV2KissatX64Img` (`8 MiB` `FnSpecGen`, `.data.rel.ro`/`SfNativeBinTableExactMem`, ALL `4/4`
   `lk_sf_v2_ad_*`, `quotInit = false` + `Eq`/`Eq.refl` → `lkEnvAddQuotPure`, simultaneous
   UNSAT+SAT `bvSolveVerifiedBin`, `WFStd3CastB`, and 12-pin `mv_kissat_cic`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2NonIndBridgeClosedX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (lkExpectedEqType lkExpectedEqReflType lkEnvAddQuotPure lkQuotCheckEqTypePure)
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Spec Spec.Model Spec.ModelCastBase Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound Spec.TcEnvMetaCastInv
open TypeChecker.Spec TypeChecker.Proofs TypeChecker.LiveAccelWp
open TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness Accel.Hook.Spec
open SingleFile SingleFile.Kernel SingleFile.KernelV2 SingleFile.SimpleInductV2
open SingleFile.ByteSemBridge SingleFile.ConcreteWitnesses SingleFile.FullWpCanon
open SingleFile.FullWpL2Api
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open SingleFile.UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open SingleFile.UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData)
open SingleFile.UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open SingleFile.UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open SingleFile.UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open SingleFile.UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open SingleFile.UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open SingleFile.UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivTcDefEqDeltaWpBase (LiveFootprint)
open SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivGEnvIndBase (GEnvIndState)
open SingleFile.UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open SingleFile.UnivMpzBoundLeReach (lkMaskNonTwoZoneObj lkHeapMaskTwoZone)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2SimpleIndSafeState (v2HeapInv v2BagOfOptPtr v2BagOfTcTmp)
open SingleFile.UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2TcClearCachesSpec)
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2LoopInvAlignState (v2AlignEnvInv)
open SingleFile.UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open SingleFile.UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem)
open SingleFile.UnivV2KissatPosWitNb5Env SingleFile.UnivV2KissatPosWitNb5
open SingleFile.UnivV2PinRoDecode
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinDynWitness
open SingleFile.UnivV2Std3GateWpBase SingleFile.UnivV2Std3GateWpTop
open SingleFile.UnivV2SimpleIndSoundTop (sfV2IndCanonΓ)
open SingleFile.UnivV2IndObsBase SingleFile.UnivV2IndObsStage3Base SingleFile.UnivV2IndObsStage4
open SingleFile.UnivV2IndObsCalleesCloseEnv
open SingleFile.UnivV2IndObsFinalCloseBuildMinorStage (V2ObsBuildMinorFieldBridge)
open SingleFile.UnivV2IndObsStage13SemTop (v2ObsIndStage1Sem v2ObsIndStage3Sem v2ObsIndPreSpec)
open SingleFile.UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open SingleFile.UnivM4ArbCircuitSound
open SingleFile.UnivV2KissatSoundCbRecog SingleFile.UnivV2KissatSoundCbExec
open SingleFile.UnivV2KissatSoundCb SingleFile.UnivV2KissatSoundCbLive
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains
open SingleFile.UnivV2QuotAndNonIndSoundTop
open SingleFile.UnivV2NonIndTcBridgeBase
open SingleFile.UnivV2NonIndTcBridgePlainSound
open SingleFile.UnivV2NonIndTcBridgeKissatSound
open SingleFile.UnivV2NonIndTcBridgeTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2NonIndBridgeClosedX64Test"

attribute [local irreducible] sfCanonΓL1 kBudget
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

private theorem nbcX64_fn_eq_of_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
    · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih hnd.2 ha' hb'

private theorem nbcX64_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact nbcX64_fn_eq_of_nodup (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem nbcX64_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := fun f hf => by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, ← lkSfV2TcX64BudgetMod_fns_scc_eq]
  exact nbcX64_tcScc_sub_budgetMod f hf

private theorem nbcX64_mvSelfCanonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) :=
  ⟨lkSfRtLive_fns_wf, congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq,
   congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq,
   lkSfV2X64CanonDeps.hAllNodup,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64SccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64SccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert⟩

/-! ## 1. Real `8 MiB` x86-64 LIVE Mode-V Non-Inductive Bridge-Closed `hAdSound` -/

/-- **Real `8 MiB` x86-64 Bridge-Closed LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) ALL-4
Non-Inductive `hAdSound` (`lkSfV2X64_kissatMv_hAdSound_nonInd_bridgeClosed`):**
instantiates `sfV2KissatMv_hAdSound_nonInd_bridgeClosed` directly on `lkSfV2X64CanonDeps` +
`lkSfV2TcX64BudgetApi` (`0` `hB`, `0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hCb`, `0` `hJitExec`,
`0` `hQuotInitFalse`, `0` `LkMpzAllocClosedOn`)! -/
theorem lkSfV2X64_kissatMv_hAdSound_nonInd_bridgeClosed
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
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
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc (fun Γ => lkSfV2TcX64SccCert.sem Γ)
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHooksNe : blk + 400#64 ≠ 0#64) (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hRawBase : ∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hFrOuterNoSlack : LkExtFramed rawOuter
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hTzRoots : ∀ p o, HeapReach H2 Roots p → H2 p = some o → lkMaskNonTwoZoneObj o = o)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hEdAtM_quot : decl = .quotDecl →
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
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hCohDecl : match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv av.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc0 : BitVec 64), tc0 ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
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
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64)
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
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins0 np0 tbl singH rsl0 ev0 csH0 pExec0
            e : BitVec 64} {pes0 : List PinEntryTuple} {mvM0 : UnivModeVBlob}
          {rest0 : Bag} {rawOuter0 : AllocMap} {F_outer0 F_call0 : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM0.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM0 H' eE res →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
            H R_c A F_call0 m →
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call0 m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM0 H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
                  (lps := lps) (Δ := Δ) (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
                  H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) :=
  sfV2KissatMv_hAdSound_nonInd_bridgeClosed lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    nbcX64_tcScc_sub_budgetMod Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
    hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
    hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind (by decide)
    addrs hAddrs hΨAd hHooksNe hopsNe hNotInd hGate hEnvEd hRef hEdBag hRawBase hFrOuterNoSlack
    hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hTzRoots hEdAtM hEdAtM_quot hRun hInv3 hOwn3
    hmE hNonEmpty hAxOk hLvlB hCohDecl hTriad hEnterInv hExitInv hCfgOf hPre3

/-! ## 2. Real `8 MiB` x86-64 LIVE Mode-V ALL-5 Bridge-Closed `hAdSound` -/

/-- **Real `8 MiB` x86-64 Bridge-Closed LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) Unified ALL-5
`hAdSound` (`lkSfV2X64_kissatMv_hAdSound_all5_bridgeClosed`):**
instantiates `sfV2KissatMv_hAdSound_all5_bridgeClosed` directly on `nbcX64_mvSelfCanonDeps` +
`lkSfV2TcX64BudgetApi` (`0` `hB`, `0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hCb`, `0` `hJitExec`,
`0` `hQuotInitFalse`, `0` `LkMpzAllocClosedOn`)! -/
theorem lkSfV2X64_kissatMv_hAdSound_all5_bridgeClosed
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvPostMono (lkSfV2TcX64SccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvAll (lkSfV2TcX64SccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)))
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
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
      sfV2AdTcEnv ro Ψ_tc (fun Γ => lkSfV2TcX64SccCert.sem Γ)
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun Γ => lkSfV2TcX64SccCert.sem Γ) ro "lk_sf_v2_ad_add_inductive"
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
      v2ObsIndStage1Sem lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun Γ => lkSfV2TcX64SccCert.sem Γ) ro rt budSub env lkenv lps np tys isU ∧
      v2ObsIndStage3Sem lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun Γ => lkSfV2TcX64SccCert.sem Γ) ro rt budSub env lkenv lps np tys isU ∧
      (∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
        (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
        V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
        V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
          (sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
            (fun Γ => lkSfV2TcX64SccCert.sem Γ) ro)) ∧
      (∃ F2, (LkLiveHeapInvCore rt H2 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H2 envPtr lkenv ⋆
        SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame ⋆ F2) m3) ∧
      v2ObsIndPreSpec lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun Γ => lkSfV2TcX64SccCert.sem Γ) ro rt envPtr stRaw (blk + 400#64) ctxRaw opsRaw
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
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = blk + 400#64 ∧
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
            (fun _ _ _ _ => False)) :=
  sfV2KissatMv_hAdSound_all5_bridgeClosed nbcX64_mvSelfCanonDeps lkSfV2TcX64BudgetApi
    lkSfV2TcX64BudgetApi nbcX64_tcScc_sub_budgetMod Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h)
    (by decide) lkSfRtLive_fns_wf hSemM hSemA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB
    hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil
    hApp hMc hMkLit hCb0 hCbBind hShortNm hGd hΨM hΨA hM0 hA0 addrs hAddrs hΨAd hΨAI hHooksNe
    hopsNe S hConst hEnvEd hRef hEdBag hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hTzRoots
    hEdAtM hRun hMpzB hInv3 hOwn3 hOk0Ax hmE hNonEmpty hTriad hEnterInv hExitInv hCfgOf hNonInd
    hInd hPre3

/-! ## 3. Real `8 MiB` x86-64 Plain-Mode Non-Inductive & ALL-5 Bridge-Closed `hAdSound` -/

/-- **Real `8 MiB` x86-64 Bridge-Closed Plain-Mode (`hooks = 0#64`) ALL-4 Non-Inductive `hAdSound`
(`lkSfV2X64_plain_hAdSound_nonInd_bridgeClosed`):**
instantiates `sfV2Plain_hAdSound_nonInd_bridgeClosed` directly on `lkSfV2X64CanonDeps` +
`lkSfV2TcX64BudgetApi` (`0` `hB`, `0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hQuotInitFalse`,
`0` `LkMpzAllocClosedOn`)! -/
theorem lkSfV2X64_plain_hAdSound_nonInd_bridgeClosed
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc (fun Γ => lkSfV2TcX64SccCert.sem Γ) Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hCohDecl : match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv av.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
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
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) :=
  sfV2Plain_hAdSound_nonInd_bridgeClosed lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    nbcX64_tcScc_sub_budgetMod ro Ψ_tc Ψ1b Ψ_ad UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
    hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0 hΨtcM hΨ1bLe (by decide) addrs hAddrs hΨAd hopsNe
    hNotInd hGate hRef hSup hDecl2 hRootDecl hRootsSub hDeclR hRun hInv3 hOwn3 hmE hNonEmpty hAxOk
    hLvlB hCohDecl hTriad hEnterInv hExitInv hPre3

/-- **Real `8 MiB` x86-64 Bridge-Closed Plain-Mode (`hooks = 0#64`) Unified ALL-5 `hAdSound`
(`lkSfV2X64_plain_hAdSound_all5_bridgeClosed`):**
instantiates `sfV2Plain_hAdSound_all5_bridgeClosed` directly on `lkSfV2X64PlainCanonDeps` +
`lkSfV2TcX64PlainBudgetApi` (`0` `hB`, `0` `v2NonIndTcBridge`, `0` `hDet`, `0` `hQuotInitFalse`,
`0` `LkMpzAllocClosedOn`)! -/
theorem lkSfV2X64_plain_hAdSound_all5_bridgeClosed
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvPostMono (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvAll (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)))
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
      let ΓAd := sfV2AdTcEnv ro Ψ_tc (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) ro "lk_sf_v2_ad_add_inductive"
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
      v2ObsIndStage1Sem lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) ro rt budSub env lkenv lps np tys isU ∧
      v2ObsIndStage3Sem lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) ro rt budSub env lkenv lps np tys isU ∧
      (∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
        (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
        V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
        V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
          (sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
            (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) ro)) ∧
      (∃ F2, (LkLiveHeapInvCore rt H2 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H2 envPtr lkenv ⋆
        SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame ⋆ F2) m3) ∧
      v2ObsIndPreSpec lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) ro rt envPtr stRaw 0#64 ctxRaw opsRaw declPtr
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
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) :=
  sfV2Plain_hAdSound_all5_bridgeClosed lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    nbcX64_tcScc_sub_plainBudgetMod ro Ψ_tc Ψ1b Ψ_ad
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h)
    (by decide) lkSfRtLive_fns_wf hSemM hSemA hShortNm hGd hΨM hΨA hM0 hA0 hΨtcM hΨ1bLe addrs
    hAddrs hΨAd hΨAI hopsNe S hConst hRef hSup hDecl2 hRootDecl hRootsSub hDeclR hRun hMpzB hInv3
    hOwn3 hmE hNonEmpty hAxOk hTriad hEnterInv hExitInv hNonInd hInd hPre3

/-! ## 4. Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Witness -/

private def nbcWitRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_v2_ad_check" then some 0x80000100#64
    else if s = "lk_sf_v2_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_v2_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_v2_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_v2_accel_cb" then some 0x80000240#64
    else none
  mem := ∅

private def nbcSatBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Real
x86-64 Bridge-Closed Master Witness (`lkSfV2NonIndBridgeClosedX64_zero_hyp_witness`, `<= std3`,
`0` Arm64 imports, `0` open structures):**
genuinely exercises our newly discharged bridge theorems on the REAL compiled `1,345`-fn `670 KB`
`8 MiB`-stack x86-64 Kissat binary `lkSfV2KissatX64Img` with **ZERO hypotheses**:
1. **Newly Discharged Compiled 4-Adapter CIC Bridge (`sfV2AdTcEnv_has_4adapters_cic_M0_fl128`)**
   instantiated BOTH on live Mode-V `lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi` at real
   `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo` AND on Plain `lkSfV2X64PlainCanonDeps` +
   `lkSfV2TcX64PlainBudgetApi` at `sfBotCodeSpec` (`M = 0, fl = 128`, `0` `hB`);
2. **Real Compiled `lkSfV2KissatX64Img` + `8 MiB` `FnSpecGen`**: real `lkSfV2KissatX64Built`,
   `LkSfV2CodeAddrsNonNull`, `RoConformsAt`, and `8 MiB` `x64Target.FnSpecGen` for
   `lk_sf_v2_check_file_mode_v_with_jit`;
3. **Live `lkSfV2AccelCodeSpec` + ALL `4/4` Compiled `lk_sf_v2_ad_*` Adapters in
   `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec`** (`M = 0, fl = 128`);
4. **Simultaneous Concrete UNSAT (`= 20`, `Unsat`) + SAT (`≠ 20`, `¬ Unsat`) `bvSolveVerifiedBin`
   + `WFStd3CastB` + `19`-Rule `EnvModel boundedHierarchy8` + Dynamic 12-Pin `mv_kissat_cic`**! -/
theorem lkSfV2NonIndBridgeClosedX64_zero_hyp_witness :
    -- 1. Newly discharged compiled 4-adapter CIC bridge on REAL X64 (BOTH Live Mode-V AND Plain!):
    ((let Ψlive := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo
      let Γ1b := foldFnEnv nbcWitRo Ψlive (sfCanonΓL1 lkSfRtLiveMod nbcWitRo) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv nbcWitRo Ψlive (fun Γ => lkSfV2TcX64SccCert.sem Γ) Γ1b
      let S_al := lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        lkTcInitSpec
      let S_fr := lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec
      let K := kBudget 0 128 6 0 + 1
      let Γrec : Env := fun g a b xs m Q _ =>
        lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
      ΓAd.Has "lk_sf_v2_ad_check"
        (lkSfAdExprCbSpec S_al (Γrec "lk_tc_check" [i64, i64, i64] [i64]) S_fr 13#32) ∧
      ΓAd.Has "lk_sf_v2_ad_ensure_sort"
        (lkSfAdExprCbSpec S_al (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64]) S_fr 7#32) ∧
      ΓAd.Has "lk_sf_v2_ad_is_prop"
        (lkSfAdIsPropSpec S_al (Γrec "lk_tc_is_prop" [i64, i64] [i32]) S_fr) ∧
      ΓAd.Has "lk_sf_v2_ad_is_def_eq"
        (lkSfAdIsDefEqSpec S_al (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) S_fr)) ∧
     (let Γ1b := foldFnEnv nbcWitRo sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod nbcWitRo)
        lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv nbcWitRo sfBotCodeSpec (fun Γ => lkSfV2TcX64PlainSccCert.sem Γ) Γ1b
      let S_al := lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        lkTcInitSpec
      let S_fr := lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec
      let K := kBudget 0 128 6 0 + 1
      let Γrec : Env := fun g a b xs m Q _ =>
        lkTcFullRecBelow (sfTcCompiledExtEnv sfBotCodeSpec) K g a b xs m Q (fun _ _ _ _ => False)
      ΓAd.Has "lk_sf_v2_ad_check"
        (lkSfAdExprCbSpec S_al (Γrec "lk_tc_check" [i64, i64, i64] [i64]) S_fr 13#32) ∧
      ΓAd.Has "lk_sf_v2_ad_ensure_sort"
        (lkSfAdExprCbSpec S_al (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64]) S_fr 7#32) ∧
      ΓAd.Has "lk_sf_v2_ad_is_prop"
        (lkSfAdIsPropSpec S_al (Γrec "lk_tc_is_prop" [i64, i64] [i32]) S_fr) ∧
      ΓAd.Has "lk_sf_v2_ad_is_def_eq"
        (lkSfAdIsDefEqSpec S_al (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) S_fr))) ∧
    -- 2. Real 1,345-fn 670 KB 8 MiB-stack x86-64 binary + FnSpecGen:
    (lkSfV2KissatX64Built lkSfV2KissatX64Img ∧
      let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
        lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
      LkSfV2CodeAddrsNonNull ro ∧ RoConformsAt lkSfV2KissatMod ro ∧
      x64Target.FnSpecGen h (some ro)
        (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
        (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
          [i64, i64, i64, i64, i64, i64] [i32])
        (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) ∧
    -- 3. Live `lkSfV2AccelCodeSpec` + ALL 4/4 compiled `lk_sf_v2_ad_*` in `lkSfV2X64CanonΓ`:
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo 0x80000240#64 [i64, i64, i64, i64] [i64]
        (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
        (fun _ _ _ _ => False) ∧
      (let Ψlive := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo
       let K := kBudget 0 128 6 0 + 1
       let Γr : Env := fun g a b xs m Q _ =>
         lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
       sfV2Ad4SpecsAt (lkSfV2X64CanonΓ nbcWitRo)
         (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
           (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) nbcWitRo)
         0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
         (Γr "lk_tc_check" [i64, i64, i64] [i64])
         (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
         (Γr "lk_tc_is_prop" [i64, i64] [i32])
         (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]))) ∧
    -- 4. Simultaneous UNSAT+SAT `bvSolveVerifiedBin` + `WFStd3CastB` + 12-pin `mv_kissat_cic`:
    ((∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            kissatUnsatBA kissatFuelBA (zeroByteArray kissatWorkCap8K))
        (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            nbcSatBA kissatFuelBA (zeroByteArray kissatWorkCap8K)),
        let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu
        let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          nbcSatBA kissatFuelBA kissatWorkCap8K hwps
        rcu = 20 ∧ kissatUnsatExpr.Unsat ∧ ¬ kissatSatExpr.Unsat ∧ rcs ≠ 20 ∧ rcu ≠ rcs) ∧
      (¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap8K 20)) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20) ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20) := by
  have hAdMv := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    nbcX64_tcScc_sub_budgetMod nbcWitRo
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain nbcWitRo)
    (lkSfV2X64_kissatAccelCodeSpec_mono nbcWitRo)
    (fun _ _ _ _ _ _ _ h => h) (by decide)
  have hAdPl := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi nbcX64_tcScc_sub_plainBudgetMod nbcWitRo
    sfBotCodeSpec sfBotCodeSpec (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ _ _ _ h => h) (by decide)
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hRo := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  have hFnSpec := (lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit).1
  have hFitU : kissatUnsatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hu : kissatUnsatBA.size = 168 := by
      change kissatUnsatProgBytes.length = 168; exact kissatUnsatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hu, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  have hFitS : nbcSatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hs : nbcSatBA.size = 104 := by
      change kissatSatProgBytes.length = 104; exact kissatSatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hs, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  obtain ⟨hwpu, hallu⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    kissatUnsatBA kissatFuelBA kissatWorkCap8K hFitU
  obtain ⟨hwps, halls⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    nbcSatBA kissatFuelBA kissatWorkCap8K hFitS
  obtain ⟨_, _, _, h20u, _⟩ := hallu hwpu
  obtain ⟨_, _, _, _, hsats⟩ := halls hwps
  have hrcu20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu = 20 :=
    evalNativeBinRc_eq_of_alignedSlabIndep bvSolve_kissatUnsat_alignedSlabIndep_20 hwpu
  have hUnsatDer : kissatUnsatExpr.Unsat :=
    (h20u hrcu20).2 kissatUnsatExpr kissatUnsatProgBytes_parse
  have hrcsNe20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      nbcSatBA kissatFuelBA kissatWorkCap8K hwps ≠ 20 :=
    (hsats kissatSatExpr kissatSatProgBytes_parse kissatSatExpr_not_unsat).1
  have hrcNe : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu ≠
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      nbcSatBA kissatFuelBA kissatWorkCap8K hwps := fun heq => hrcsNe20 (heq.symm.trans hrcu20)
  obtain ⟨hEmp8, _, _, _, _, _, hDecCic, _, _, ⟨hPass8, _, _, _⟩, ⟨_, hEval20⟩, _⟩ :=
    nv_univV2PinDyn_zero_hyp
  refine ⟨⟨hAdMv, hAdPl⟩, ⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hFnSpec⟩,
    ⟨lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null nbcWitRo rfl,
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 nbcWitRo
       (lkSfV2X64_kissatAccelCodeSpec_mono nbcWitRo) (fun _ _ _ _ _ _ _ h => h)
       ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨⟨hwpu, hwps, hrcu20, hUnsatDer, kissatSatExpr_not_unsat, hrcsNe20, hrcNe⟩,
     hEmp8, hPass8, hDecCic.2.2, hEval20⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2NonIndBridgeClosedX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2NonIndBridgeClosedX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2X64_kissatMv_hAdSound_nonInd_bridgeClosed
  , ``lkSfV2X64_kissatMv_hAdSound_all5_bridgeClosed
  , ``lkSfV2X64_plain_hAdSound_nonInd_bridgeClosed
  , ``lkSfV2X64_plain_hAdSound_all5_bridgeClosed
  , ``lkSfV2NonIndBridgeClosedX64_zero_hyp_witness ]

#assert_std3 lkSfV2X64_kissatMv_hAdSound_nonInd_bridgeClosed
#assert_std3 lkSfV2X64_kissatMv_hAdSound_all5_bridgeClosed
#assert_std3 lkSfV2X64_plain_hAdSound_nonInd_bridgeClosed
#assert_std3 lkSfV2X64_plain_hAdSound_all5_bridgeClosed
#assert_std3 lkSfV2NonIndBridgeClosedX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2NonIndBridgeClosedX64Test
