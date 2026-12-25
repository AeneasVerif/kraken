/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound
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
# X64 Real-Binary Live Mode-V Non-Inductive `hAdSound` & Unconditional `quotInit = false` Test
(`Lk4fSfV2KissatModeVNonIndX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and
compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` on the exported `0`-hypothesis witness!

Instantiates BOTH newly closed deliverables directly on the **REAL compiled `1,345`-function,
`670 KB`, `8 MiB`-stack x86-64 binary `lkSfV2KissatX64Img`** (`lkSfV2X64CanonDeps` +
`lkSfV2TcX64BudgetApi`, **ZERO `hB`, ZERO `hCb`, ZERO `hJitExec`, ZERO `hQuotInitFalse`, ZERO
global pin assumptions, REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**):
1. **`lkSfV2X64_kissatMv_hAdSound_nonInd_uncond`**: REAL LIVE-HOOK (`hooks = blk + 400#64 ≠ 0#64`)
   Mode-V Kissat aligned two-zone non-inductive `hAdSound` across ALL `4` non-inductive kinds
   (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false` AND `true`!) with
   full declaration containment (`LkEnvContainsDecl ∧ VEnvContainsDecl`) AND live 12-pin
   `mv_kissat_cic` `lk_tc_accel_dispatch` soundness!
2. **`lkSfV2X64_plain_hAdSound_nonInd_noQuotInitHyp`**: Plain-mode aligned two-zone non-inductive
   `hAdSound` eliminating `hQuotInitFalse` (`0` `hB`, `0` `hQuotInitFalse`) directly on
   `lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi`!
3. **`lkSfV2KissatModeVNonIndX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   compile-time `#eval`-verified `0`-hypothesis constructive witness genuinely exercising BOTH
   the `quotInit = false` first-time `.quotDecl` initialization construction (`kmvLkEnvEqInitFalse`
   with `quotInit = false` + `Eq`/`Eq.refl` → `lkEnvAddQuotPure = .ok lkenv'` with
   `lkenv'.quotInit = true` ∧ `LkEnvContainsDecl lkenv' .quotDecl` ∧ `VEnvContainsDecl` on
   `VEnv.addQuot`) AND the live Mode-V Kissat non-inductive soundness layer on real compiled
   `lkSfV2KissatX64Img` (`8 MiB` `FnSpecGen`, `.data.rel.ro`/`SfNativeBinTableExactMem`, live
   `lkSfV2AccelCodeSpec` + ALL `4/4` `lk_sf_v2_ad_*`, compiled `lk_env_add_quot` +
   `lk_sf_v2_check_decl_hooks`, simultaneous UNSAT+SAT `bvSolveVerifiedBin` soundness,
   `WFStd3CastB`, and dynamic `12`-pin `mv_kissat_cic` pass/miss + `evalNativeBinRc = 20`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2KissatModeVNonIndX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (lkExpectedEqType lkExpectedEqReflType lkEnvAddQuotPure lkQuotCheckEqTypePure)
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.Proofs TypeChecker.LiveAccelWp
open TypeChecker.EngineProofs (lkTcInitSpec)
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
open SingleFile.UnivAddDeclCoreWp (lkDeclLevelParams)
open SingleFile.UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open SingleFile.UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open SingleFile.UnivArenaSnapWpZone (sfOpsDenEnvFramedZone sfOpsLkHeapDenFramedZone)
open SingleFile.UnivArenaSnapWpZoneOps (sfEnvAddDecl0Spec sfEnvAddQuot0Spec)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcEnvBridgeBase (CodeSpecLe)
open SingleFile.UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2TcClearCachesSpec)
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
open SingleFile.UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open SingleFile.UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open SingleFile.UnivM4ArbCircuitSound
open SingleFile.UnivV2KissatSoundCbRecog SingleFile.UnivV2KissatSoundCbExec
open SingleFile.UnivV2KissatSoundCb SingleFile.UnivV2KissatSoundCbLive
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains
open SingleFile.UnivV2QuotAndNonIndSoundTop
open SingleFile.UnivV2KissatMvNonIndQuotInitCore
open SingleFile.UnivV2KissatMvNonIndQuotInit
open SingleFile.UnivV2KissatMvNonIndZone
open SingleFile.UnivV2KissatMvNonIndAddDecl
open SingleFile.UnivV2KissatMvNonIndSound
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatModeVNonIndX64Test"

attribute [local irreducible] sfCanonΓL1 kBudget
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

private theorem kmvX64_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with
    | nil => exact fun ha => nomatch ha
    | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

/-! ## 1. Real `8 MiB` x86-64 Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Non-Inductive
`hAdSound` (ALL `4` Kinds, `0` `hQuotInitFalse`, `0` `hCb`, `0` `hJitExec`, `0` `hB`) -/

/-- **Real `8 MiB` x86-64 Unconditional Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat
Non-Inductive `hAdSound` (`lkSfV2X64_kissatMv_hAdSound_nonInd_uncond`):**
instantiates `sfV2KissatMv_hAdSound_nonInd_discharged` directly on the REAL compiled `1,345`-fn
`670 KB` `8 MiB`-stack x86-64 Kissat binary (`lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi`):
- ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for
  BOTH `quotInit = false` AND `quotInit = true`!),
- **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`** (NO `hooks = 0#64` shortcut!),
- **ZERO `hB`, ZERO `hCb`, ZERO `hJitExec`, ZERO `hQuotInitFalse`, ZERO global pins**,
- Full declaration containment (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`),
- Paired with live-hook dynamic 12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness! -/
theorem lkSfV2X64_kissatMv_hAdSound_nonInd_uncond
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (lkSfV2X64CanonΨ1b Ψexec ro))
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
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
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
      sfV2AdTcEnv ro Ψ_tc (fun Γ => lkSfV2TcX64SccCert.sem Γ)
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64) (hpDENe : pDE ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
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
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hBridge :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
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
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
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
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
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
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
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
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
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
            (fun _ _ _ _ => False)))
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
  sfV2KissatMv_hAdSound_nonInd_discharged lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    kmvX64_tcScc_sub_budgetMod Ψexec Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h) hΨtcM
    hΨtcLe hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
    hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind (by decide)
    (by decide) hShortNm hGd hΨM hΨA hM0 hA0 addrs hAddrs hAdRo hΨAd hHooksNe hopsNe hpChkNe hpESNe
    hpDENe hNotInd hGate hEnvEd hRef hEdBag hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hEdAtM
    hEdAtM_quot hRun hMpzCl hInv3 hOwn3 hOk0Ax hLvlB hmE hNonEmpty hDet hCfgOf hBridge hPre3

/-- **Real `8 MiB` x86-64 Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` WITHOUT
`hQuotInitFalse` (`lkSfV2X64_plain_hAdSound_nonInd_noQuotInitHyp`):**
instantiates `sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp` directly on
`lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi` (`0` `hB`, `0` `hQuotInitFalse`)! -/
theorem lkSfV2X64_plain_hAdSound_nonInd_noQuotInitHyp
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨTcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨTcLe : CodeSpecLe Ψ_tc (lkSfV2X64CanonΨ1b sfBotCodeSpec ro))
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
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
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hCheckCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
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
            (fun _ _ _ _ => False))
    (hEnsureSortCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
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
            (fun _ _ _ _ => False))
    (hIsPropCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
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
            (fun _ _ _ _ => False))
    (hIsDefEqCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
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
      (fun _ _ _ _ => False) :=
  sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    kmvX64_tcScc_sub_budgetMod ro Ψ_tc Ψ1b Ψ_ad UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
    hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h) hShortNm hGd hΨM hΨA hM0 hA0 hΨTcM hΨTcLe
    (by decide) (by decide) addrs hAddrs hAdRo hΨAd hopsNe hNotInd hGate hRef hSup hDecl2
    hRootDecl hRootsSub hDeclR hRun hMpzCl hInv3 hOwn3 hmE hNonEmpty hAxOk hLvlB hDet hCfgOf
    hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb hPre3

/-! ## 2. Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Witness -/

private def kmvWitRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_v2_ad_check" then some 0x80000100#64
    else if s = "lk_sf_v2_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_v2_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_v2_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_v2_accel_cb" then some 0x80000240#64
    else none
  mem := ∅

private def kmvEqIndVal : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Eq", [lkStrName1 "u"], lkExpectedEqType (lkStrName1 "u")⟩
    numParams := 2, numIndices := 1, all := [lkStrName1 "Eq"], ctors := [lkStrName2 "Eq" "refl"]
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }

private def kmvEqReflVal : LkConstructorVal :=
  { toConstantVal := ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
      lkExpectedEqReflType (lkStrName1 "u")⟩
    induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }

private def kmvLkEnvEqInitFalse : LkEnv :=
  { constants := [(lkStrName1 "Eq", .inductInfo kmvEqIndVal),
                  (lkStrName2 "Eq" "refl", .ctorInfo kmvEqReflVal)]
    quotInit := false, trustLevel := 0 }

private theorem kmvLkEnvEqInitFalse_addQuot :
    kmvLkEnvEqInitFalse.quotInit = false ∧
    lkQuotCheckEqTypePure kmvLkEnvEqInitFalse = true ∧
    ∃ lkenv' : LkEnv,
      lkEnvAddQuotPure kmvLkEnvEqInitFalse = .ok lkenv' ∧
      lkenv'.quotInit = true ∧
      LkEnvContainsDecl lkenv' .quotDecl ∧
      VEnvContainsDecl Spec.VEnv.empty.addQuot .quotDecl := by
  have hFindEq : kmvLkEnvEqInitFalse.find? (lkStrName1 "Eq") = some (.inductInfo kmvEqIndVal) := by
    simp [LkEnv.find?, kmvLkEnvEqInitFalse]
  have hFindRefl : kmvLkEnvEqInitFalse.find? (lkStrName2 "Eq" "refl") =
      some (.ctorInfo kmvEqReflVal) := by
    simp [LkEnv.find?, kmvLkEnvEqInitFalse, lkStrName1, lkStrName2]
  have hChk : lkQuotCheckEqTypePure kmvLkEnvEqInitFalse = true := by
    unfold lkQuotCheckEqTypePure
    rw [hFindEq]
    dsimp only [kmvEqIndVal]
    rw [show (lkExpectedEqType (lkStrName1 "u")).eqv _ = true from lkExpr_eqWith_refl false _,
      ite_eq_left rfl, hFindRefl]
    dsimp only [LkConstInfo.levelParams, LkConstInfo.type, LkConstInfo.toConstantVal, kmvEqReflVal]
    exact lkExpr_eqWith_refl false _
  have hUtf8Ne : ∀ {a b : String}, a ≠ b → a.toUTF8.toList ≠ b.toUTF8.toList := fun h heq =>
    VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)
  have hNeStr : ∀ {s1 s2 : String}, s1 ≠ s2 →
      ∀ {p1 p2 : LkName}, LkName.str p1 s1.toUTF8.toList ≠ LkName.str p2 s2.toUTF8.toList :=
    fun h _ _ heq => hUtf8Ne h (by injection heq)
  have hNeEqQ : lkStrName1 "Eq" ≠ lkStrName1 "Quot" := hNeStr (by decide)
  have hNeReflMk : lkStrName2 "Eq" "refl" ≠ lkStrName2 "Quot" "mk" := hNeStr (by decide)
  have hNeReflL : lkStrName2 "Eq" "refl" ≠ lkStrName2 "Quot" "lift" := hNeStr (by decide)
  have hNeReflI : lkStrName2 "Eq" "refl" ≠ lkStrName2 "Quot" "ind" := hNeStr (by decide)
  have hNeMkL : lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "lift" := hNeStr (by decide)
  have hNeMkI : lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "ind" := hNeStr (by decide)
  have hNeLI : lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := hNeStr (by decide)
  have hNe12 : ∀ a b c : String, lkStrName1 a ≠ lkStrName2 b c := fun _ _ _ heq => by cases heq
  have hNotQ : kmvLkEnvEqInitFalse.contains (lkStrName1 "Quot") = false := by
    simp [LkEnv.contains, LkEnv.find?, kmvLkEnvEqInitFalse, hNeEqQ, (hNe12 "Quot" "Eq" "refl").symm]
  have hNotMk : kmvLkEnvEqInitFalse.contains (lkStrName2 "Quot" "mk") = false := by
    simp [LkEnv.contains, LkEnv.find?, kmvLkEnvEqInitFalse, hNe12 "Eq" "Quot" "mk", hNeReflMk]
  have hNotL : kmvLkEnvEqInitFalse.contains (lkStrName2 "Quot" "lift") = false := by
    simp [LkEnv.contains, LkEnv.find?, kmvLkEnvEqInitFalse, hNe12 "Eq" "Quot" "lift", hNeReflL]
  have hNotI : kmvLkEnvEqInitFalse.contains (lkStrName2 "Quot" "ind") = false := by
    simp [LkEnv.contains, LkEnv.find?, kmvLkEnvEqInitFalse, hNe12 "Eq" "Quot" "ind", hNeReflI]
  let lkenv' : LkEnv :=
    { constants :=
        (lkStrName2 "Quot" "ind", .quotInfo Env.QuotProofs.lkQuotIndVal) ::
        (lkStrName2 "Quot" "lift", .quotInfo Env.QuotProofs.lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo Env.QuotProofs.lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo Env.QuotProofs.lkQuotVal) :: kmvLkEnvEqInitFalse.constants
      quotInit := true
      trustLevel := 0 }
  have hAdd : lkEnvAddQuotPure kmvLkEnvEqInitFalse = .ok lkenv' := by
    unfold lkEnvAddQuotPure
    have hqi : kmvLkEnvEqInitFalse.quotInit = false := rfl
    rw [hqi, hChk, hNotQ, hNotMk, hNotL, hNotI]
    rfl
  have hLkC : LkEnvContainsDecl lkenv' .quotDecl := by
    intro nm hnm
    simp only [lkDeclDeclaredNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact ⟨.quotInfo Env.QuotProofs.lkQuotVal, by
        simp [lkenv', LkEnv.find?, lkStrName1, lkStrName2]⟩
    · exact ⟨.quotInfo Env.QuotProofs.lkQuotMkVal, by
        simp [lkenv', LkEnv.find?, hNeMkI.symm, hNeMkL.symm]⟩
    · exact ⟨.quotInfo Env.QuotProofs.lkQuotLiftVal, by
        simp [lkenv', LkEnv.find?, hNeLI.symm]⟩
    · exact ⟨.quotInfo Env.QuotProofs.lkQuotIndVal, by
        simp [lkenv', LkEnv.find?]⟩
  have hVC : VEnvContainsDecl Spec.VEnv.empty.addQuot .quotDecl := by
    have h1 : vNameQuot ≠ vNameQuotMk := by intro h; cases h
    have h2 : vNameQuot ≠ vNameQuotLift := by intro h; cases h
    have h3 : vNameQuot ≠ vNameQuotInd := by intro h; cases h
    have h4 : vNameQuotMk ≠ vNameQuotLift := fun h =>
      hUtf8Ne (by decide : "mk" ≠ "lift") (by injection h)
    have h5 : vNameQuotMk ≠ vNameQuotInd := fun h =>
      hUtf8Ne (by decide : "mk" ≠ "ind") (by injection h)
    have h6 : vNameQuotLift ≠ vNameQuotInd := fun h =>
      hUtf8Ne (by decide : "lift" ≠ "ind") (by injection h)
    intro nm hnm
    simp only [lkDeclDeclaredNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, vQuotType⟩, by
        rw [lkNameToVName_lkStrName1]; change Spec.VEnv.empty.addQuot.constants vNameQuot = _
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h1, h2, h3]⟩
    · exact ⟨⟨1, vQuotMkType⟩, by
        rw [lkNameToVName_lkStrName2]; change Spec.VEnv.empty.addQuot.constants vNameQuotMk = _
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h4, h5]⟩
    · exact ⟨⟨2, vQuotLiftType⟩, by
        rw [lkNameToVName_lkStrName2]; change Spec.VEnv.empty.addQuot.constants vNameQuotLift = _
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h6]⟩
    · exact ⟨⟨1, vQuotIndType⟩, by
        rw [lkNameToVName_lkStrName2]; change Spec.VEnv.empty.addQuot.constants vNameQuotInd = _
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw]⟩
  exact ⟨rfl, hChk, lkenv', hAdd, rfl, hLkC, hVC⟩

private def kmvSatBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray

private theorem kmvSatBA_parse : BVProg.parse kmvSatBA.data.toList = some kissatSatExpr :=
  kissatSatProgBytes_parse

private theorem kmvUnsatBA_parse : BVProg.parse kissatUnsatBA.data.toList = some kissatUnsatExpr :=
  kissatUnsatProgBytes_parse

private theorem kmvBv_toInt_take {w : Nat} (v : BitVec w) : v.toInt.take w = (v.toNat : Int) := by
  dsimp only [Int.take]
  have hlt : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hnn : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem kmvU64ToLeBytes_eq_int_toBytes (v : BitVec 64) :
    u64ToLeBytes v = Int.toBytes 8 v.toInt := by
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]; rfl
  rw [hnat, ← kmvBv_toInt_take v]; exact Int.toBytes_emod 8 v.toInt

private theorem kmvEq_u64ToLeBytes_cell64 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  rw [kmvU64ToLeBytes_eq_int_toBytes]
  change Eq ((Int.toBytes 8 v.toInt).At p) =
    Eq ((Int.toBytes (i64.bytes) ((toBits i64 v).setWidth (8 * i64.bytes)).toInt).At p)
  rfl

private theorem kmvEvalBytesAt_single {roAddr : RoEnv} {ca : CodeAddrEnv}
    {nm : Sym} {al : Nat} {g : Bool} {ba : ByteArray} {bs : List UInt8}
    (h : ({ name := nm, align := al, items := [.bytes ba], isGlobal := g } :
      RodataDef).evalBytesAt roAddr ca = some bs) :
    bs = ba.data.toList := by
  unfold RodataDef.evalBytesAt at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
    List.append_nil, Option.some.injEq] at h
  exact h.symm

private theorem kmvEvalBytesAt_bvSolveEntry {ro : RoState} {bs : List UInt8}
    (h : RodataItem.listEvalBytesAt ro.addr ro.codeAddr
      (nativeBinEntryRodataItems lkSfV2BvSolveTableEntry) = some bs) :
    ∃ pTrig pFn : BitVec 64,
      ro.addr "lk_sf_nb_trig_bv_solve" = some pTrig ∧
      ro.codeAddr "bv_solve_bytes_buf" = some pFn ∧
      bs = u64ToLeBytes pTrig ++
           u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize) ++
           u64ToLeBytes pFn ++
           u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap) ++
           u64ToLeBytes 0#64 := by
  unfold nativeBinEntryRodataItems lkSfV2BvSolveTableEntry VerifiedNativeBin.toTableEntry
    bvSolveVerifiedBin at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure] at h
  cases htr : ro.addr "lk_sf_nb_trig_bv_solve" with
  | none => rw [htr] at h; simp at h
  | some pTrig =>
    rw [htr] at h; simp only [Option.map_some] at h
    cases hfn : ro.codeAddr "bv_solve_bytes_buf" with
    | none => rw [hfn] at h; simp at h
    | some pFn =>
      rw [hfn] at h; simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨pTrig, pFn, rfl, rfl, ?_⟩
      simp only [Int64.toBitVec_zero, BitVec.add_zero, List.append_nil] at h
      simpa [bvSolveVerifiedBin, List.append_assoc] using h.symm

private theorem kmvBvSolveEntry_eq_tableMem (p : BitVec 64) (ev : NativeBinEntryVal) :
    Eq ((u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++ u64ToLeBytes ev.fnPtr ++
      u64ToLeBytes ev.maxWork ++ u64ToLeBytes ev.outLen).At p) =
    lkSfNativeBinTableMem p [ev] := by
  have h8 : ∀ v : BitVec 64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have h16 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen).length = 16 := rfl
  have h24 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++
      u64ToLeBytes ev.fnPtr).length = 24 := rfl
  have h32 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++
      u64ToLeBytes ev.fnPtr ++ u64ToLeBytes ev.maxWork).length = 32 := rfl
  rw [eq_append_At p _ _ (by rw [h32, h8]; decide), h32,
      eq_append_At p _ _ (by rw [h24, h8]; decide), h24,
      eq_append_At p _ _ (by rw [h16, h8]; decide), h16,
      eq_append_At p _ _ (by rw [h8, h8]; decide), h8,
      kmvEq_u64ToLeBytes_cell64, kmvEq_u64ToLeBytes_cell64,
      kmvEq_u64ToLeBytes_cell64, kmvEq_u64ToLeBytes_cell64, kmvEq_u64ToLeBytes_cell64]
  simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, sep_emp]

private theorem kmvRodataMemAt_cons_elim {roAddr : RoEnv} {ca : CodeAddrEnv}
    {d : RodataDef} {ds : List RodataDef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (rodataMemAt roAddr ca (d :: ds) ⋆ R) m) :
    ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
      (Eq (bs.At p) ⋆ (rodataMemAt roAddr ca ds ⋆ R)) m := by
  dsimp only [rodataMemAt] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, _, _, _, h12⟩, hR⟩
  exact ⟨p, bs, ha, he, sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩) (sep_assoc _ _ _)⟩

private theorem kmvMvKissat_len_eq : mv_kissat.length = 2018 := by t_kernel_rfl

private theorem kmvX64_rodata_extract_exactTable {ro : RoState}
    (hconf : RoConformsAt lkSfV2KissatMod ro) :
    ∃ (tblPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tblPtr ⋆ R) ro.mem := by
  obtain ⟨_, R0, hm0⟩ := hconf
  have hroEq : lkSfV2KissatMod.rodata =
      [ RodataDef.ofBytes "lk_sf_nb_trig_bv_solve"
          lkSfV2BvSolveTableEntry.triggerName.toUTF8 1 false
      , { name := "lk_sf_native_bin_table", align := 8
          items := nativeBinEntryRodataItems lkSfV2BvSolveTableEntry, isGlobal := true }
      , { name := "lk_sf_native_bin_count", align := 8
          items := [.bytes (ByteArray.mk (u64ToLeBytes 1#64).toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_bytes", align := 8
          items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
          items := [.bytes (ByteArray.mk (u64ToLeBytes 2018#64).toArray)]
          isGlobal := true } ] := by
    have hne : mv_kissat.isEmpty = false := by decide
    unfold lkSfV2KissatMod lkSfV2FullModWithRodata mkLkSfV2NativeBinRodataDefs
      mkNativeBinRodataDefs mkLkSfV2BuiltinMvRodataDefs
    dsimp only; rw [hne, kmvMvKissat_len_eq]; rfl
  rw [hroEq] at hm0
  obtain ⟨pStr, bsStr, haStr, heStr, hm1⟩ := kmvRodataMemAt_cons_elim hm0
  obtain ⟨mStr, mRest1, hu1, hd1, hStr, hm1r⟩ := sep_iff.mp hm1
  obtain ⟨tblPtr, bsTbl, haTbl, heTbl, hm2⟩ := kmvRodataMemAt_cons_elim hm1r
  obtain ⟨mTbl, mRest2, hu2, hd2, hTbl, hm2r⟩ := sep_iff.mp hm2
  have hbsStr : bsStr = bvSolveVerifiedBin.triggerName.toUTF8.data.toList :=
    kmvEvalBytesAt_single heStr
  obtain ⟨pTrig, fnPtr, htrEq, hfnEq, hbsTbl⟩ := kmvEvalBytesAt_bvSolveEntry heTbl
  have hpTrigEq : pStr = pTrig := Option.some.inj (haStr.symm.trans htrEq)
  subst hpTrigEq; subst hbsStr; subst hbsTbl
  let ev : NativeBinEntryVal :=
    { trigPtr := pStr
      trigLen := BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize
      fnPtr := fnPtr
      maxWork := BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap
      outLen := 0#64 }
  have hTblMem : lkSfNativeBinTableMem tblPtr [ev] mTbl := by
    rw [← kmvBvSolveEntry_eq_tableMem tblPtr ev]; exact hTbl
  have hFull : (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆
      lkSfNativeBinTableMem tblPtr [ev] ⋆ Eq mRest2) ro.mem := by
    have h1 := sep_iff.mpr ⟨mStr, mRest1, hu1, hd1, hStr,
      sep_iff.mpr ⟨mTbl, mRest2, hu2, hd2, hTblMem, rfl⟩⟩
    dsimp only [bytes]; fperm h1
  have hImp : ∀ m,
      (lkSfNativeBinTableMem tblPtr [ev] ⋆
        (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆ emp)) m →
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tblPtr m := by
    intro m hm
    refine ⟨by decide, [(ev, bvSolveVerifiedBin.triggerName.toUTF8.data.toList)], rfl, ?_, hm⟩
    intro i hi _
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    refine ⟨hfnEq, rfl, rfl, rfl, ?_, BitVec.isLt _⟩
    dsimp only [ev, List.getElem_cons_zero]; decide
  refine ⟨tblPtr, Eq mRest2, haTbl, sep_mono hImp ?_⟩
  rw [sep_emp]; fperm hFull

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Real
x86-64 Live Mode-V Non-Inductive & `quotInit = false` Master Witness (`<= std3`, `0` Arm64
imports, `0` open structures):**
jointly inhabits ALL `5` pillars on the REAL compiled `1,345`-fn `670 KB` `8 MiB`-stack x86-64
binary `lkSfV2KissatX64Img` with **ZERO hypotheses**:
1. **Real Compiled `lkSfV2KissatX64Img` + `.data.rel.ro`/`SfNativeBinTableExactMem` + `8 MiB`
   `FnSpecGen`**: real `lkSfV2KissatX64Built`, `LkSfV2CodeAddrsNonNull`, `RoConformsAt`,
   `SfNativeBinTableExactMem` → `SfNativeBinTableMem` (extracted from real `.data.rel.ro`), and
   `8 MiB` `x64Target.FnSpecGen` for `lk_sf_v2_check_file_mode_v_with_jit`;
2. **Live `lkSfV2AccelCodeSpec` + ALL `4/4` Compiled `lk_sf_v2_ad_*` Adapters in
   `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec`** (`M = 0, fl = 128`);
3. **Constructive `quotInit = false` `.quotDecl` Initialization + Compiled `lk_env_add_quot`**:
   concrete `kmvLkEnvEqInitFalse` (`quotInit = false` + valid `Eq`/`Eq.refl`) →
   `lkEnvAddQuotPure kmvLkEnvEqInitFalse = .ok lkenv'` with `lkenv'.quotInit = true` ∧
   `LkEnvContainsDecl lkenv' .quotDecl` ∧ `VEnvContainsDecl Spec.VEnv.empty.addQuot .quotDecl`,
   PLUS `SfStreamSoundDeclContainsCastB8 []` and real compiled `lk_env_add_quot` +
   `lk_sf_v2_check_decl_hooks`;
4. **Simultaneous UNSAT + SAT `bvSolveVerifiedBin` Soundness + `WFStd3CastB` + `12`-Pin
   `mv_kissat_cic`**: concrete UNSAT `kissatUnsatBA` (`rcu = 20`, `Unsat`) + concrete SAT
   `kmvSatBA` (`¬ Unsat`, `rcs ≠ 20`, `rcu ≠ rcs`) + `m4_no_constant_stub_faithful_bvSolve`,
   `V2Nb5EnvPinnedFaithfulB8` + 19-rule `ValidQbe3WhnfRulesCastB` + `EnvModel boundedHierarchy8` +
   consistency (`¬ ∃ t, HasTypeCastB ... False`);
5. **Dynamic 12-Pin `mv_kissat_cic` Pass/Miss & `evalNativeBinRc = 20`**:
   `¬ lkSfEnvPassesPins {} (kwPinSpecs kissatWorkCap8K 20)`,
   `lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20)`,
   `decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20)`, and
   `evalNativeBinRc ... kissatUnsatBA kissatFuelBA 8192 ... = 20`! -/
theorem lkSfV2KissatModeVNonIndX64_zero_hyp_witness :
    -- 1. Real 1,345-fn 670 KB 8 MiB-stack x86-64 binary + `.data.rel.ro` ExactMem + FnSpecGen:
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
        (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
      ∃ (tblPtr : BitVec 64) (R : Mem 64 → Prop),
        ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tblPtr ⋆ R) ro.mem ∧
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ R) ro.mem) ∧
    -- 2. Live `lkSfV2AccelCodeSpec` + ALL 4/4 compiled `lk_sf_v2_ad_*` in `lkSfV2X64CanonΓ`:
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain kmvWitRo 0x80000240#64 [i64, i64, i64, i64] [i64]
        (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
        (fun _ _ _ _ => False) ∧
      (let Ψlive := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain kmvWitRo
       let K := kBudget 0 128 6 0 + 1
       let Γr : Env := fun g a b xs m Q _ =>
         lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
       sfV2Ad4SpecsAt (lkSfV2X64CanonΓ kmvWitRo)
         (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
           (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) kmvWitRo)
         0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
         (Γr "lk_tc_check" [i64, i64, i64] [i64])
         (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
         (Γr "lk_tc_is_prop" [i64, i64] [i32])
         (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]))) ∧
    -- 3. Constructive `quotInit = false` `.quotDecl` initialization + compiled `lk_env_add_quot`:
    ((kmvLkEnvEqInitFalse.quotInit = false ∧
      lkQuotCheckEqTypePure kmvLkEnvEqInitFalse = true ∧
      ∃ lkenv' : LkEnv,
        lkEnvAddQuotPure kmvLkEnvEqInitFalse = .ok lkenv' ∧
        lkenv'.quotInit = true ∧
        LkEnvContainsDecl lkenv' .quotDecl ∧
        VEnvContainsDecl Spec.VEnv.empty.addQuot .quotDecl) ∧
      SfStreamSoundDeclContainsCastB8 [] ∧
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec ∧
      (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          SingleFile.UnivV2DriverBodyCloseChain.lkSfV2AdPostPreDeclsHooks).Has
        "lk_sf_v2_check_decl_hooks"
        (SingleFile.UnivV2CapstoneSoundStepBase.sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
          (sfCanonΓL1 lkSfRtLiveMod RoState.empty))) ∧
    -- 4. Simultaneous concrete UNSAT (`= 20`, `Unsat`) + SAT (`≠ 20`, `¬ Unsat`) circuits on
    --    `bvSolveVerifiedBin` + `WFStd3CastB` + `19`-rule `EnvModel boundedHierarchy8`:
    ((∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            kissatUnsatBA kissatFuelBA (zeroByteArray kissatWorkCap8K))
        (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            kmvSatBA kissatFuelBA (zeroByteArray kissatWorkCap8K)),
        let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu
        let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          kmvSatBA kissatFuelBA kissatWorkCap8K hwps
        NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
          kissatWorkCap8K rcu ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin kmvSatBA kissatFuelBA
          kissatWorkCap8K rcs ∧
        rcu = 20 ∧ kissatUnsatExpr.Unsat ∧ ¬ kissatSatExpr.Unsat ∧ rcs ≠ 20 ∧ rcu ≠ rcs) ∧
      (¬ ∃ c : UInt64, ∀ (b0 b1 : ByteArray) (workCap : Nat)
        (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap)),
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          b0 b1 workCap hwp = c) ∧
      (let R5 : VDefEq → Prop :=
         m4ArbNb5WhnfRules lkV2EvalNbName lkV2NbWpName v2KissatNbCodec
           [bvSolveVerifiedBin] budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat
       V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
          lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
          budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
        ∃ oc5,
          WFStd3CastB (fun k => k ≤ 8) budV2Nb5Kissat8 budV2Nb5Kissat8 envV2Nb5Kissat oc5 ∧
          ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat oc5 R5 ∧
          (∃ M : ConstInterp boundedHierarchy8,
            EnvModel boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
              (envV2Nb5Kissat.addDefEqs R5) M ∧
            HasAllStdHooks boundedHierarchy8 (envV2Nb5Kissat.addDefEqs R5) M ∧
            DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
              (envV2Nb5Kissat.addDefEqs R5) M ∧
            OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
              (envV2Nb5Kissat.addDefEqs R5) M oc5) ∧
          (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules budV2Nb5Kissat8 R5)
            (envV2Nb5Kissat.addDefEqs R5) oc5 0 (fun _ => 0) [] t (.const stdFalseName [])))) ∧
    -- 5. Dynamic 12-pin `mv_kissat_cic` pass/miss + `evalNativeBinRc = 20`:
    ((¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap8K 20)) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20) ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20) := by
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hRo := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  have hFnSpec := (lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit).1
  obtain ⟨tblEx, Rex, hTblExAddr, hTblExMem⟩ := kmvX64_rodata_extract_exactTable hRo.2.1
  have hFitU : kissatUnsatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hu : kissatUnsatBA.size = 168 := by
      change kissatUnsatProgBytes.length = 168; exact kissatUnsatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hu, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  have hFitS : kmvSatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hs : kmvSatBA.size = 104 := by
      change kissatSatProgBytes.length = 104; exact kissatSatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hs, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  obtain ⟨hwpu, hallu⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    kissatUnsatBA kissatFuelBA kissatWorkCap8K hFitU
  obtain ⟨hwps, halls⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    kmvSatBA kissatFuelBA kissatWorkCap8K hFitS
  obtain ⟨hsiu, _, _, h20u, _⟩ := hallu hwpu
  obtain ⟨hsis, _, _, _, hsats⟩ := halls hwps
  have hrcu20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu = 20 :=
    evalNativeBinRc_eq_of_alignedSlabIndep bvSolve_kissatUnsat_alignedSlabIndep_20 hwpu
  have hUnsatDer : kissatUnsatExpr.Unsat := (h20u hrcu20).2 kissatUnsatExpr kmvUnsatBA_parse
  have hrcsNe20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kmvSatBA kissatFuelBA kissatWorkCap8K hwps ≠ 20 :=
    (hsats kissatSatExpr kmvSatBA_parse kissatSatExpr_not_unsat).1
  have hrcNe : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu ≠
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kmvSatBA kissatFuelBA kissatWorkCap8K hwps := fun heq => hrcsNe20 (heq.symm.trans hrcu20)
  obtain ⟨hEmp8, _, _, _, _, _, hDecCic, _, _, ⟨hPass8, _, _, _⟩,
    ⟨hPf147, hEval20⟩, _⟩ := nv_univV2PinDyn_zero_hyp
  obtain ⟨oc5, hwf5⟩ := wfStd3B_to_wfStd3CastB nv_envV2Nb5Kissat_wfStd3B8
  have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := oc5) hPf147).2
  have hFalse5 : envV2Nb5Kissat.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    nv_envV2Nb5Kissat_wfStd3B8_ext.2.1.1 _ _
      (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_false)
  have ⟨_, hMod5, hNoF5⟩ :=
    wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwf5 hV5 hFalse5
  obtain ⟨⟨_, hQuotSafe⟩, ⟨hStream0, _, _⟩, _, ⟨hHooksHas, _⟩⟩ :=
    lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness
  refine ⟨⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hFnSpec,
      ⟨tblEx, Rex, hTblExAddr, hTblExMem,
        sep_mono (fun _ hx => sfNativeBinTableExactMem_to_mem hx) hTblExMem⟩⟩,
    ⟨lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null kmvWitRo rfl,
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 kmvWitRo
       (lkSfV2X64_kissatAccelCodeSpec_mono kmvWitRo) (fun _ _ _ _ _ _ _ h => h)
       ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨kmvLkEnvEqInitFalse_addQuot, hStream0, hQuotSafe, hHooksHas⟩,
    ⟨⟨hwpu, hwps, hsiu, hsis, hrcu20, hUnsatDer, kissatSatExpr_not_unsat, hrcsNe20, hrcNe⟩,
     m4_no_constant_stub_faithful_bvSolve,
     ⟨hPf147, ⟨oc5, hwf5, hV5, hMod5, hNoF5⟩⟩⟩,
    ⟨hEmp8, hPass8, hDecCic.2.2, hEval20⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2KissatModeVNonIndX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2KissatModeVNonIndX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2X64_kissatMv_hAdSound_nonInd_uncond
  , ``lkSfV2X64_plain_hAdSound_nonInd_noQuotInitHyp
  , ``lkSfV2KissatModeVNonIndX64_zero_hyp_witness ]

#assert_std3 lkSfV2X64_kissatMv_hAdSound_nonInd_uncond
#assert_std3 lkSfV2X64_plain_hAdSound_nonInd_noQuotInitHyp
#assert_std3 lkSfV2KissatModeVNonIndX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2KissatModeVNonIndX64Test
