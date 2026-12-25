/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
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
# X64 Real-Binary Kissat & Native Execution Soundness Leaf Test
(`Lk4fSfV2KissatSoundX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`, `0`
`maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and
compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` on ALL exported `0`-hypothesis witnesses!

Instantiates the `0`-`hCb`, `0`-`hJitExec`, `0`-`hΓ1b`, `0`-global-pin, **REAL LIVE-HOOK
(`hooks ≠ 0#64`)** Kissat & native execution soundness theorems directly on the **REAL compiled
`1,345`-function, `670 KB`, `8 MiB`-stack x86-64 binary `lkSfV2KissatX64Img`**:
1. **`lkSfV2X64_kissatAccelCb_live_sound`**: live 3-tier compiled `lk_sf_v2_accel_cb` soundness on
   `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `0` `hB`, `0` `hJitExec`, `0` global pin
   assumptions, live Tier-2 `bv_solve_bytes_buf` via `lkSfNativeBinsCodeSpec ro
   [bvSolveVerifiedBin]`, returning `V2KissatLiveNb5Hit` on every hit!).
2. **`lkSfV2X64_kissatTryReduceAccelGated_live_sound`**: REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`)
   `lk_cpp0_try_reduce_accel_gated` soundness on `lkSfV2TcX64BudgetApi` (`0` `hB`, `0` `hJitExec`,
   `0` global pins!), executing `lk_sf_v2_accel_cb` → `lk_sf_v2_native_bin5_cb` → LIVE
   `bv_solve_bytes_buf` + `lk_sf_verify_env_pinned` → `V2KissatLiveNb5Hit ∧ V2DynHitSoundB8` +
   `IsDefEqCastB`!
3. **`lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed`**: REAL LIVE-HOOK
   (`cfg.base.hooks ≠ 0#64`), `0`-`hCb`, `0`-`hJitExec`, `0`-`hΓ1b` master soundness directly on
   `lkSfV2X64CanonΓ`, `lkSfV2AdCodeSpec`, `lkSfV2AccelCodeSpec`, and `lkSfNativeBinsCodeSpec ro
   [bvSolveVerifiedBin]` — exporting LIVE `lk_tc_accel_dispatch` in `sfFullCompiledTcEnv` &
   `sfMasterTcCbClosedEnv`, ALL `7` TC entries in BOTH `Γrec` and `lkSfV2X64CanonΓ ro`, ALL `4/4`
   compiled `lk_sf_v2_ad_*` adapters, unconditional `bvSolveVerifiedBin` `ModuleOk`, AND dynamic
   `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`!
4. **`lkSfV2X64_kissat_addDecl_nonInd_sound`**: REAL LIVE-HOOK (`cfg.base.hooks = blk + 400#64 ≠
   0#64`), `0`-`hCb`, `0`-`hJitExec`, `0`-`hB` non-inductive `lk_env_add_decl` soundness + live
   `mv_kissat_cic` 12-pin `lk_tc_accel_dispatch` soundness directly on `lkSfV2X64CanonDeps` +
   `lkSfV2TcX64BudgetApi`!
5. **`lkSfV2KissatSoundX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   compile-time `#eval`-verified `0`-hypothesis constructive witness covering ALL `6` pillars:
   (1) Real `lkSfV2KissatX64Built` + `.data.rel.ro`/`.rodata` at `2^63` + `8 MiB` `FnSpecGen`,
   (2) Live `lkSfV2AccelCodeSpec` + ALL `4/4` `lk_sf_v2_ad_*` in `lkSfV2X64CanonΓ`,
   (3) Simultaneous UNSAT (`kissatUnsatBA`, `= 20`, `Unsat`) + SAT (`ksSatBA`, `≠ 20`, `¬ Unsat`)
       + `m4_no_constant_stub_faithful_bvSolve`,
   (4) `WFStd3CastB` + `envV2Nb5Kissat` `m4ArbNb5WhnfRules` 19-rule validity, `IsDefEqCastB`
       conservativity, 5-part `EnvModel boundedHierarchy8`, AND `¬ ∃ t, HasTypeCastB ... False`,
   (5) Dynamic 12-pin `mv_kissat_cic` + empty-env miss + `Amd64.Native.byteSemRoRel8M` `Spec`,
       non-vacuity, and existential `Returns`,
   (6) Concrete MR 194 new-definition & theorem witnesses: `SfNativeBinTableExactMem` +
       `sfNativeBinTableExactMem_to_mem` on REAL `lkSfV2KissatX64Img` `.data.rel.ro`, concrete
       `lk_sf_v2_accel_cb_kissat_tier13_null_miss` (`sbaH = 0, pm = 0`, `0` `hJitExec`), AND
       `lkEnvCovPinsCacheSound`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2KissatSoundX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.Proofs TypeChecker.LiveAccelWp
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpState2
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
open SingleFile.UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open SingleFile.UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open SingleFile.UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open SingleFile.UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open SingleFile.UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open SingleFile.UnivAddDeclCoreWp (lkDeclLevelParams)
open SingleFile.UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open SingleFile.UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open SingleFile.UnivArenaSnapWpZone (sfOpsDenEnvFramedZone sfOpsLkHeapDenFramedZone)
open SingleFile.UnivArenaSnapWpZoneOps (sfEnvAddDecl0Spec)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg sfRcReach lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcStrictBridgeBase SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivTcEnvBridgeBase (CodeSpecLe)
open SingleFile.UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivMpzBoundLeBase SingleFile.UnivMpzBoundLeReach
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2KissatPosWitNb5Env SingleFile.UnivV2KissatPosWitNb5
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinDynWitness
open SingleFile.UnivV2Std3GateWpBase SingleFile.UnivV2Std3GateWpTop
open SingleFile.UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open SingleFile.UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open SingleFile.UnivM4ArbCircuitSound
open SingleFile.UnivV2KissatSoundCbRecog SingleFile.UnivV2KissatSoundCbExec
open SingleFile.UnivV2KissatSoundCb SingleFile.UnivV2KissatSoundCbLive
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatSoundX64Test"

attribute [local irreducible] sfCanonΓL1 kBudget
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

private def ksWitRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_v2_ad_check" then some 0x80000100#64
    else if s = "lk_sf_v2_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_v2_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_v2_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_v2_accel_cb" then some 0x80000240#64
    else none
  mem := ∅

private theorem ksWitRo_adOpsMatch :
    SfV2AdOpsRoMatch ksWitRo 0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 1. Real `8 MiB` x86-64 Live 3-Tier Kissat Callback & Live-Hook Gated Soundness -/

/-- **Real `8 MiB` x86-64 Live Kissat `lk_sf_v2_accel_cb` Dynamic Soundness
(`lkSfV2X64_kissatAccelCb_live_sound`):**
instantiates `lkSfV2AccelCb_kissat_live_sound` directly on real compiled `8 MiB` x86-64
`lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, **ZERO `hB`, ZERO `hJitExec`, ZERO
`V2ModeVJitExecSound`, ZERO global pin assumptions!**). -/
theorem lkSfV2X64_kissatAccelCb_live_sound
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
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
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) :=
  lkSfV2AccelCb_kissat_live_sound lkSfV2TcX64BudgetApi ro Ψ Γbase hxb hΨM hΓ₀ hΨNb
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit (by decide) hrt0 hwctx0 he0 hRecAr hPlug hmEnv hCache
    hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm hOut

/-- **Real `8 MiB` x86-64 LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) `lk_cpp0_try_reduce_accel_gated`
Soundness (`lkSfV2X64_kissatTryReduceAccelGated_live_sound`):**
instantiates `sfV2Kissat_tryReduceAccelGated_live_sound` directly on `lkSfV2TcX64BudgetApi`
(**ZERO `hB`, ZERO `hJitExec`, ZERO global pin assumptions, REAL LIVE `cfg.base.hooks ≠ 0#64`**!).
-/
theorem lkSfV2X64_kissatTryReduceAccelGated_live_sound
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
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
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec raw e fuel0 : BitVec 64}
    {R_loc0 R_ext R : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {lps : List LkName} {Δ : VLCtx}
    {mEnv mExt m : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64) (hraw0 : raw ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hPlug : SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32 H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H
      (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q)))
    (hE : LiveExprIn H e eE)
    (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e)
    (hm : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
      Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (werr' = 0#32 → res ≠ 0#64 →
        V2KissatLiveNb5Hit lkenv mvM H' eE res ∧
        V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
          (lps := lps) (Δ := Δ) PinPass H' eE res ∧
        ∀ {e' Aty : VExpr},
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ res r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          fuel0 werr' 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m Q
      (fun _ _ _ _ => False) :=
  sfV2Kissat_tryReduceAccelGated_live_sound lkSfV2TcX64BudgetApi ro Ψ_in Ψ Γbase hxb hΨinM hΓ₀
    hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit cfg hmE (by decide) hHooksNe hCb0 hCbBind hrt0 hraw0 hRecAr
    hHitToDyn hPlug hmEnv hCache hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm hOut

/-! ## 2. Real `1,345`-Fn `lkSfV2X64CanonΓ` Live-Hook (`hooks ≠ 0#64`) Master & `addDecl` -/

private theorem ksX64_tcScc_sub_budgetMod :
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

private theorem ksX64_budget_k_le {j : Nat} (hj : j < kBudget 0 128 6 0 + 1) :
    4194304 + (sfTcNonRecDepth + j) * 1024 ≤ 7864320 := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := rfl
  have h2 : (sfTcNonRecDepth + j) * 1024 ≤ 26 * 129 * 1024 :=
    Nat.mul_le_mul_right 1024 (hEq ▸ h1)
  have hM0 : 4194304 + 26 * 129 * 1024 ≤ 7864320 :=
    lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)
  exact Nat.le_trans (Nat.add_le_add_left h2 4194304) hM0

private theorem ksX64_fullRecBelow_all7_cic_in
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH} {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        g a b xs m Q (fun _ _ _ _ => False)) := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs},
      fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) →
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) := by
    intro fn rk k xs m Q _ hrk hk hrec
    refine (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mpr
      ⟨kBudget 0 k rk 0, ?_, hrec⟩
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
  have hMem : ∀ f ∈ [lk_tc_whnf, lk_tc_infer, lk_tc_is_def_eq, lk_tc_check,
      lk_tc_ensure_sort_core, lk_tc_ensure_sort, lk_tc_is_prop, lean__tc_ensure_sort],
      f ∈ lkTcFullRecMod.fns := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns]
  exact ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf) (hMem _ (by simp)) (by decide) hk
      (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer) (hMem _ (by simp)) (by decide) hk
      (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift (fn := lk_tc_is_def_eq) (hMem _ (by simp)) (by decide) hk
        (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
          fun _ H' _ hbr hm' h =>
            ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
    fun hk hv hm hfp hSe hd hdlp hΔ hLvlB =>
      hLift (fn := lk_tc_check) (hMem _ (by simp)) (by decide) hk
        (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
      let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')
      ⟨hLift (fn := lk_tc_ensure_sort_core) (hMem _ (by simp)) (by decide) hk
        (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
       hLift (fn := lk_tc_ensure_sort) (rk := 5) (hMem _ (by simp)) (by decide) (Nat.le_refl 128)
        (by
          have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' =>
            ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (ok = true → P H' r))
            hk hv hm hfp hSe hSs hd hBw heT
            fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
              let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
              ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
          have hpos := kBudget_pos 0 128 5 0
          rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
          refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
            (by simp [lkTcCoreRecFns]) ?_
          dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
          have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
            have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
          exact fullWrapExpEH hs hLe lean__tc_ensure_sort (hMem _ (by simp)) _ rfl hm hfp
            (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
    fun hk hv hm hfp hSe hd hlc hpre =>
      hLift (fn := lk_tc_is_prop) (hMem _ (by simp)) (by decide) hk
        (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

private theorem ksX64_tcAll7_lift_canonΓ (ro : RoState)
    {Frame : Type} {InBound bud env oc lkenv v okV tc}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (h : sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        g a b xs m Q (fun _ _ _ _ => False))) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128 (lkSfV2X64CanonΓ ro) := by
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    ksX64_tcScc_sub_budgetMod (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) ro
    (fun _ _ _ _ _ _ _ hx => hx) hΨM hΨLe
  have hLift : ∀ (fn : Fn), fn ∈ lkTcFullRecMod.fns → fn.name ∈ lkSfTcEngine_fns.map Fn.name →
      ∀ xs m Q X,
        lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
          fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False) →
        lkSfV2X64CanonΓ ro fn.name fn.as fn.rs xs m Q X := by
    intro fn hfn hTc xs m Q X hbelow
    obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mp hbelow
    have hB := ksX64_budget_k_le hj
    have hB' : 4194304 + sfTcNonRecDepth * 1024 + j * 1024 ≤ 7864320 := by
      rw [Nat.add_mul, ← Nat.add_assoc] at hB; exact hB
    have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ y m0 P E,
        sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs y m0 P E →
        semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
          (lkSfV2X64CanonΓ1b ro) (4194304 + sfTcNonRecDepth * 1024)
          lkSfV2TcX64SccCert.chunks ex.name ex.as ex.rs y m0 P E :=
      fun ex hex y m0 P E hx =>
        (hCore.2.1 (Nat.le_trans (Nat.le_add_right _ _) hB')).2 ex hex y m0 P E E hx
    exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro hTc
      (lkTcFullRecEnv_le_semL2 lkSfV2TcX64BudgetApi (Nat.le_add_right _ _) hExt hB' hfn hrec)
  have hMem : ∀ f ∈ [lk_tc_whnf, lk_tc_infer, lk_tc_is_def_eq, lk_tc_check,
      lk_tc_ensure_sort_core, lk_tc_ensure_sort, lk_tc_is_prop],
      f ∈ lkTcFullRecMod.fns ∧ f.name ∈ lkSfTcEngine_fns.map Fn.name := by
    intro f hf
    have hTcNm : ∀ s ∈ ["lk_tc_whnf", "lk_tc_infer", "lk_tc_is_def_eq", "lk_tc_check",
        "lk_tc_ensure_sort_core", "lk_tc_ensure_sort", "lk_tc_is_prop"],
        s ∈ lkSfTcEngine_fns.map Fn.name := by
      intro s hs
      have hct : (lkSfTcEngine_fns.map Fn.name).contains s = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact List.contains_iff_mem.mp hct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_whnf" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_infer" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_is_def_eq" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_check" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_ensure_sort_core" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_ensure_sort" (by simp)⟩
    · exact ⟨by simp [lkTcFullRecMod, lkTcFullRecFns, lkTcCoreRecFns],
        hTcNm "lk_tc_is_prop" (by simp)⟩
  exact ⟨fun hk hv hi hfp hSe hd hT =>
      hLift lk_tc_whnf (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
        (h.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hd hT),
   fun hk hv hi hfp hSe hde hlc hpre =>
      hLift lk_tc_infer (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
        (h.2.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hde hlc hpre),
   fun hk hv hi hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift lk_tc_is_def_eq (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
        (h.2.2.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS
          htrT htrS hp),
   fun hk hv hi hfp hSe hde hdlp heq hlb =>
      hLift lk_tc_check (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
        (h.2.2.2.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hde hdlp heq hlb),
   fun hk hv hi hfp hSe hSs hd hBw hx heT =>
      ⟨hLift lk_tc_ensure_sort_core (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
          (h.2.2.2.2.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hSs hd hBw hx heT).1,
       hLift lk_tc_ensure_sort (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
          (h.2.2.2.2.1 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hSs hd hBw hx heT).2⟩,
   fun hk hv hi hfp hSe hde hlc hpre =>
      hLift lk_tc_is_prop (hMem _ (by simp)).1 (hMem _ (by simp)).2 _ _ _ _
        (h.2.2.2.2.2 (X := fun _ _ _ _ => False) hk hv hi hfp hSe hde hlc hpre)⟩

/-- **Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ`) REAL LIVE-HOOK
(`cfg.base.hooks ≠ 0#64`), Zero-`hCb`, Zero-`hJitExec`, Zero-`hΓ1b` Dynamic Master Soundness +
Simultaneous M4 UNSAT & SAT Arbitrary-Circuit Soundness:**
wires REAL LIVE `cfg.base.hooks ≠ 0#64` (`sfV2Kissat_tcAccelDispatch_live_sound` on
`lkSfV2TcX64BudgetApi`) directly with `sfTcAll7CicIn` in BOTH `Γrec` AND `lkSfV2X64CanonΓ ro`,
ALL `4/4` compiled `lk_sf_v2_ad_*` adapters in `lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec`,
unconditional `bvSolveVerifiedBin` `ModuleOk`, AND dynamic `PinPass →
m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`! -/
theorem lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (Ψ_in : CodeSpecEnv) (ro : RoState) (Γbase : Env) {Γ₀ : Env}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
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
    {pAccelCb : BitVec 64} (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hPinToNb45 : PinPass →
      VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env ∧
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    let R : VDefEq → Prop := fun df =>
      m4ArbNb4WhnfRules nsQ C [bvSolveVerifiedBin] bud env lkenv df ∨
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] bud env lkenv df
    -- 1. REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) `lk_tc_accel_dispatch` in BOTH
    --    `sfFullCompiledTcEnv Ψ` AND `725`-fn `sfMasterTcCbClosedEnv ro Ψ`:
    (∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec e : BitVec 64}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
      {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
      {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
      {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
      {m : Mem 64} {Q : Post [i64]},
      (∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
        V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
          (lps := lps) (Δ := Δ) PinPass H' eE res) →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R_c A F_call m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m',
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
          H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call m' →
        (ar ≠ 0#64 →
          (∃ eE, LiveExprIn H e eE ∧
            V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
            V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
              (lps := lps) (Δ := Δ) PinPass H' eE ar) ∧
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    -- 2. Unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`:
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    -- 3. All `7` compiled TC entries in BOTH `Γrec` AND real `1,345`-fn `lkSfV2X64CanonΓ ro`:
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    -- 4. All `4/4` compiled V2 TC adapters in `lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec`:
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
    -- 5. Dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`:
    (PinPass →
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v0 Γ
          e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v0 Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
        HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M oc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc
        0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∀ (b0u b1u b0s b1s : ByteArray) (wu ws : Nat) (eu es : BVLogicalExpr),
        b0u.size + b1u.size + wu ≤ qbe3MaxBytes →
        b0s.size + b1s.size + ws ≤ qbe3MaxBytes →
        BVProg.parse b0u.data.toList = some eu →
        BVProg.parse b0s.data.toList = some es →
        ¬ es.Unsat →
        ∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            (zeroByteArray wu))
          (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            (zeroByteArray ws)),
          let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            wu hwpu
          let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            ws hwps
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0u b1u wu rcu ∧
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0s b1s ws rcs ∧
          (rcu = 20 → eu.Unsat ∧ rcu ≠ rcs) ∧
          rcs ≠ 20)) := by
  have h7Rec := ksX64_fullRecBelow_all7_cic_in hmE hs hdI hdE
  refine ⟨fun hHitToDyn hState hd hRE heT hQ =>
      sfV2Kissat_tcAccelDispatch_live_sound lkSfV2TcX64BudgetApi ro Ψ_in Ψ Γbase hxb hΨinM hΨM
        hΓ₀ hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
        hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit cfg hmE (by decide) hHooksNe hCb0 hCbBind
        hrt0 hRecAr hHitToDyn hState hd hRE heT hQ,
    fun _ hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        bvSolve_universal_alignedSlabIndep hmem,
    h7Rec, ksX64_tcAll7_lift_canonΓ ro hΨM hΨLe h7Rec,
    lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ro hΨM hΨLe hAd,
    fun hPin => ?_⟩
  obtain ⟨hF4, hPF5⟩ := hPinToNb45 hPin
  exact m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound hwfCast hFalse hF4 hPF5

/-- **Real `8 MiB` x86-64 REAL LIVE-HOOK (`cfg.base.hooks = blk + 400#64 ≠ 0#64`), Zero-`hCb`,
Zero-`hB`, Zero-`hJitExec` Non-Inductive `lk_env_add_decl` Soundness
(`lkSfV2X64_kissat_addDecl_nonInd_sound`):**
instantiates live-hook `sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound` directly on
`lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi` (`M = 0, fl = 128`, `0` budget hypotheses)! -/
theorem lkSfV2X64_kissat_addDecl_nonInd_sound
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : Env.AddDeclProofs.CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {Ψ_tc : CodeSpecEnv} (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (lkSfV2X64CanonΨ1b Ψexec ro))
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
    {pAccelCb : BitVec 64} (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE tc : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (addrs : LkTcCallbackAddrs)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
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
        cfg.base.tc = tc ∧
        cfg.base.rt ≠ 0#64 ∧
        cfg.base.hooks = blk + 400#64 ∧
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
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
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
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64}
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
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)))
    (hPre0 : sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False))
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
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec
            e : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
          {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM H' eE res →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R_c A F_call m →
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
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
  sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    ksX64_tcScc_sub_budgetMod Ψexec Ψ_in ro Ψ_ad Γbase hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h)
    hΨtcM hΨtcLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
    hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind (by decide)
    (by decide) hShortNm hGd hΨM hΨA hM0 hA0 hHooksNe hRecAr hNotInd hGate hRef hSup hDecl2
    hRootDecl hInv3 hOpsAl addrs hAdRo hZone3 hOk0Ax hLvlB hmE hNonEmpty hDet hCfgOf hBridge hPre0
    hPre3

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

private def ksSatBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray

private theorem ksSatBA_parse : BVProg.parse ksSatBA.data.toList = some kissatSatExpr :=
  kissatSatProgBytes_parse

private theorem ksUnsatBA_parse : BVProg.parse kissatUnsatBA.data.toList = some kissatUnsatExpr :=
  kissatUnsatProgBytes_parse

private theorem ksBv_toInt_take {w : Nat} (v : BitVec w) : v.toInt.take w = (v.toNat : Int) := by
  dsimp only [Int.take]
  have hlt : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hnn : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem ksU64ToLeBytes_eq_int_toBytes (v : BitVec 64) :
    u64ToLeBytes v = Int.toBytes 8 v.toInt := by
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]
    rfl
  rw [hnat, ← ksBv_toInt_take v]
  exact Int.toBytes_emod 8 v.toInt

private theorem ksEq_u64ToLeBytes_cell64 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  rw [ksU64ToLeBytes_eq_int_toBytes]
  change Eq ((Int.toBytes 8 v.toInt).At p) =
    Eq ((Int.toBytes (i64.bytes) ((toBits i64 v).setWidth (8 * i64.bytes)).toInt).At p)
  rfl

private theorem ksEvalBytesAt_single {roAddr : RoEnv} {ca : CodeAddrEnv}
    {nm : Sym} {al : Nat} {g : Bool} {ba : ByteArray} {bs : List UInt8}
    (h : ({ name := nm, align := al, items := [.bytes ba], isGlobal := g } :
      RodataDef).evalBytesAt roAddr ca = some bs) :
    bs = ba.data.toList := by
  unfold RodataDef.evalBytesAt at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
    List.append_nil, Option.some.injEq] at h
  exact h.symm

private theorem ksEvalBytesAt_bvSolveEntry {ro : RoState} {bs : List UInt8}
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

private theorem ksBvSolveEntry_eq_tableMem (p : BitVec 64) (ev : NativeBinEntryVal) :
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
      ksEq_u64ToLeBytes_cell64, ksEq_u64ToLeBytes_cell64,
      ksEq_u64ToLeBytes_cell64, ksEq_u64ToLeBytes_cell64,
      ksEq_u64ToLeBytes_cell64]
  simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, sep_emp]

private theorem ksRodataMemAt_cons_elim {roAddr : RoEnv} {ca : CodeAddrEnv}
    {d : RodataDef} {ds : List RodataDef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (rodataMemAt roAddr ca (d :: ds) ⋆ R) m) :
    ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
      (Eq (bs.At p) ⋆ (rodataMemAt roAddr ca ds ⋆ R)) m := by
  dsimp only [rodataMemAt] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, _, _, _, h12⟩, hR⟩
  have hm' : ((Eq (bs.At p) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩
  exact ⟨p, bs, ha, he, sep_cast hm' (sep_assoc _ _ _)⟩

private theorem ksMvKissat_len_eq : mv_kissat.length = 2018 := by t_kernel_rfl

private theorem ksX64_rodata_extract_exactTable {ro : RoState}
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
    dsimp only; rw [hne, ksMvKissat_len_eq]; rfl
  rw [hroEq] at hm0
  obtain ⟨pStr, bsStr, haStr, heStr, hm1⟩ := ksRodataMemAt_cons_elim hm0
  obtain ⟨mStr, mRest1, hu1, hd1, hStr, hm1r⟩ := sep_iff.mp hm1
  obtain ⟨tblPtr, bsTbl, haTbl, heTbl, hm2⟩ := ksRodataMemAt_cons_elim hm1r
  obtain ⟨mTbl, mRest2, hu2, hd2, hTbl, hm2r⟩ := sep_iff.mp hm2
  have hbsStr : bsStr = bvSolveVerifiedBin.triggerName.toUTF8.data.toList :=
    ksEvalBytesAt_single heStr
  obtain ⟨pTrig, fnPtr, htrEq, hfnEq, hbsTbl⟩ := ksEvalBytesAt_bvSolveEntry heTbl
  have hpTrigEq : pStr = pTrig := Option.some.inj (haStr.symm.trans htrEq)
  subst hpTrigEq; subst hbsStr; subst hbsTbl
  let ev : NativeBinEntryVal :=
    { trigPtr := pStr
      trigLen := BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize
      fnPtr := fnPtr
      maxWork := BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap
      outLen := 0#64 }
  have hTblMem : lkSfNativeBinTableMem tblPtr [ev] mTbl := by
    rw [← ksBvSolveEntry_eq_tableMem tblPtr ev]; exact hTbl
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
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine ⟨hfnEq, rfl, rfl, rfl, ?_, BitVec.isLt _⟩
    dsimp only [ev, List.getElem_cons_zero]
    decide
  refine ⟨tblPtr, Eq mRest2, haTbl, ?_⟩
  have hReassoc : ((lkSfNativeBinTableMem tblPtr [ev] ⋆
      (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆ emp)) ⋆ Eq mRest2) ro.mem :=
    by rw [sep_emp]; fperm hFull
  exact sep_mono hImp hReassoc

private def ksTier13NullS4 : Spec [i64, i64, i64, i64] [i64] :=
  fun (_, _, _, _, ()) m Q _ => Q (0#64, ()) m

private def ksTier13NullS5 : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, _, _, _, ()) m Q _ => Q (0#64, ()) m

private def ksTier13NullΓ : Env := fun nm as bs =>
  if h4 : nm = "lk_sf_v2_native_bin_cb" ∧ as = [i64, i64, i64, i64] ∧ bs = [i64] then
    h4.2.1 ▸ h4.2.2 ▸ ksTier13NullS4
  else if h5 : nm = "lk_sf_v2_native_bin5_cb" ∧ as = [i64, i64, i64, i64, i64] ∧ bs = [i64] then
    h5.2.1 ▸ h5.2.2 ▸ ksTier13NullS5
  else if hm : nm = "lk_sf_v2_mode_v_cb" ∧ as = [i64, i64, i64, i64] ∧ bs = [i64] then
    hm.2.1 ▸ hm.2.2 ▸ ksTier13NullS4
  else fun _ _ _ _ => False

private theorem ksCell64_val_at (p v : BitVec 64) :
    cell64 p v ((u64ToLeBytes v).At p) := by
  rw [← ksEq_u64ToLeBytes_cell64]

private theorem ksCell32_zero_at (p : BitVec 64) :
    cell (t := i32) p 0#32 ((List.replicate 4 (0 : UInt8)).At p) := by
  change (Int.toBytes 4 (0#32 : BitVec 32).toInt).At p = (List.replicate 4 (0 : UInt8)).At p
  rw [show Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) by decide]

private theorem ksTier13_null_miss_witness :
    ∃ m0 : Mem 64,
      Func.wpRoInd ksWitRo ksTier13NullΓ sfBotCodeSpec lk_sf_v2_accel_cb.body
        (0x100#64, 0x10000#64, 0x200#64, 0x10200#64, ()) m0
        (fun (r, ()) m' => r = 0#64 ∧ m' = m0) (fun _ _ _ _ => False) := by
  let pWctx : BitVec 64 := 0x10000#64
  let pEnvP : BitVec 64 := 0x10100#64
  let pActx : BitVec 64 := 0x10200#64
  let pHk   : BitVec 64 := 0x10300#64
  let pMctx : BitVec 64 := 0x10400#64
  let pNb   : BitVec 64 := 0x10500#64
  have hMkAt : ∀ (p : BitVec 64) (ws : List (BitVec 64)),
      p.toNat + ws.length * 8 < 2 ^ 64 →
      ∃ m1, array64 p ws m1 ∧ ∀ q, q ∈ m1 →
        ∃ i < ws.length * 8, q = p + BitVec.ofNat 64 i := by
    intro p ws hfit
    induction ws generalizing p with
    | nil =>
      refine ⟨([] : List UInt8).At p, by rw [array64_nil, eq_nil_At p], fun q hq => by
        obtain ⟨_, hi, _⟩ := (mem_At_iff [] p q).mp hq; simp at hi⟩
    | cons w tl ih =>
      have hfit' : (p + 8#64).toNat + tl.length * 8 < 2 ^ 64 := by
        simp only [List.length_cons] at hfit; bv_omega
      obtain ⟨mtl, htl, hdom⟩ := ih (p + 8#64) hfit'
      have hdisj : ((u64ToLeBytes w).At p).inter mtl = ∅ := by
        apply ExtHashMap.ext_getElem?; intro q; rw [ExtHashMap.getElem?_empty]
        cases hq : (((u64ToLeBytes w).At p).inter mtl)[q]? with
        | none => rfl
        | some _ =>
          have hm : q ∈ ((u64ToLeBytes w).At p).inter mtl :=
            ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hm
          obtain ⟨i, hi, hqi⟩ := (mem_At_iff (u64ToLeBytes w) p q).mp hm.1
          obtain ⟨j, hj, hqj⟩ := hdom q hm.2
          have hlen : (u64ToLeBytes w).length = 8 := rfl
          rw [hlen] at hi; simp only [List.length_cons] at hfit
          have hEq : p + BitVec.ofNat 64 i = p + 8#64 + BitVec.ofNat 64 j := hqi.symm.trans hqj
          bv_omega
      refine ⟨((u64ToLeBytes w).At p).union mtl, ?_, fun q hq => ?_⟩
      · rw [array64_cons]
        exact sep_iff.mpr ⟨(u64ToLeBytes w).At p, mtl, rfl, hdisj, ksCell64_val_at p w, htl⟩
      · rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
        simp only [List.length_cons] at hfit ⊢
        rcases hq with h1 | h2
        · obtain ⟨i, hi, hqi⟩ := (mem_At_iff (u64ToLeBytes w) p q).mp h1
          have hlen : (u64ToLeBytes w).length = 8 := rfl
          rw [hlen] at hi; exact ⟨i, by omega, hqi⟩
        · obtain ⟨j, hj, hqj⟩ := hdom q h2
          exact ⟨j + 8, by omega, by rw [hqj]; bv_omega⟩
  have hDisjRange : ∀ {m1 m2 : Mem 64} {a1 a2 n1 n2 : Nat},
      a1 + n1 ≤ a2 → a2 + n2 < 2 ^ 64 →
      (∀ q, q ∈ m1 → ∃ i < n1, q = BitVec.ofNat 64 a1 + BitVec.ofNat 64 i) →
      (∀ q, q ∈ m2 → ∃ j < n2, q = BitVec.ofNat 64 a2 + BitVec.ofNat 64 j) →
      m1.inter m2 = ∅ := by
    intro m1 m2 a1 a2 n1 n2 hle hlt hm1 hm2
    apply ExtHashMap.ext_getElem?; intro q; rw [ExtHashMap.getElem?_empty]
    cases hq : (m1.inter m2)[q]? with
    | none => rfl
    | some _ =>
      have hm : q ∈ m1.inter m2 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hm
      obtain ⟨i, hi, h1⟩ := hm1 q hm.1; obtain ⟨j, hj, h2⟩ := hm2 q hm.2
      have hEq := h1.symm.trans h2
      bv_omega
  have hMkArr : ∀ (a : Nat) (ws : List (BitVec 64)), a + 256 < 2 ^ 64 → ws.length * 8 ≤ 256 →
      ∃ m1, array64 (BitVec.ofNat 64 a) ws m1 ∧
        ∀ q, q ∈ m1 → ∃ i < 256, q = BitVec.ofNat 64 a + BitVec.ofNat 64 i := fun a ws ha hle => by
    have ha' : (BitVec.ofNat 64 a).toNat + ws.length * 8 < 2 ^ 64 := by bv_omega
    obtain ⟨m1, hm1, hd1⟩ := hMkAt (BitVec.ofNat 64 a) ws ha'
    exact ⟨m1, hm1, fun q hq => let ⟨i, hi, hqi⟩ := hd1 q hq; ⟨i, Nat.lt_of_lt_of_le hi hle, hqi⟩⟩
  obtain ⟨mActx, hmActx, hdActx⟩ := hMkArr 0x10200 [pMctx, pNb] (by decide) (by decide)
  obtain ⟨mHk, hmHk, hdHk⟩ :=
    hMkArr 0x10300 [0#64, 0x300#64, 0x400#64, 1#64] (by decide) (by decide)
  obtain ⟨mMctx, hmMctx, hdMctx⟩ := hMkArr 0x10400
    [0x500#64, pHk, 0x600#64, 0#64, 0#64, 0#64, 0x700#64, 0x800#64, 0#64, 0#64, 0#64, 0#64, 0#64]
    (by decide) (by decide)
  obtain ⟨mNb, hmNb, hdNb⟩ := hMkArr 0x10500
    [0x500#64, 0x400#64, 1#64, 0x900#64, 1#64, 0xa00#64, 0xb00#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64] (by decide) (by decide)
  have hmWctx_c1 : cell64 pWctx pEnvP ((u64ToLeBytes pEnvP).At pWctx) :=
    ksCell64_val_at pWctx pEnvP
  have hmWctx_c2 : cell (t := i32) (pWctx + 64#64) 0#32
      ((List.replicate 4 (0 : UInt8)).At (pWctx + 64#64)) := ksCell32_zero_at (pWctx + 64#64)
  have hdW12 : ((u64ToLeBytes pEnvP).At pWctx).inter
      ((List.replicate 4 (0 : UInt8)).At (pWctx + 64#64)) = ∅ :=
    hDisjRange (a1 := 0x10000) (a2 := 0x10040) (n1 := 8) (n2 := 4) (by decide) (by decide)
      (fun q hq => by
        obtain ⟨i, hi, hqi⟩ := (mem_At_iff (u64ToLeBytes pEnvP) pWctx q).mp hq
        exact ⟨i, hi, hqi⟩)
      (fun q hq => by
        obtain ⟨j, hj, hqj⟩ := (mem_At_iff (List.replicate 4 0) (pWctx + 64#64) q).mp hq
        exact ⟨j, by simpa using hj, by simpa [pWctx] using hqj⟩)
  let mWctx := ((u64ToLeBytes pEnvP).At pWctx).union
    ((List.replicate 4 (0 : UInt8)).At (pWctx + 64#64))
  have hmWctx : (cell64 pWctx pEnvP ⋆ cell (t := i32) (pWctx + 64#64) 0#32) mWctx :=
    sep_iff.mpr ⟨_, _, rfl, hdW12, hmWctx_c1, hmWctx_c2⟩
  have hdWctx : ∀ q, q ∈ mWctx →
      ∃ i < 256, q = BitVec.ofNat 64 0x10000 + BitVec.ofNat 64 i := by
    intro q hq; dsimp only [mWctx] at hq
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
    rcases hq with h1 | h2
    · obtain ⟨i, hi, hqi⟩ := (mem_At_iff (u64ToLeBytes pEnvP) pWctx q).mp h1
      have hlen : (u64ToLeBytes pEnvP).length = 8 := rfl; rw [hlen] at hi
      exact ⟨i, by omega, hqi⟩
    · obtain ⟨j, hj, hqj⟩ := (mem_At_iff (List.replicate 4 0) (pWctx + 64#64) q).mp h2
      simp only [List.length_replicate] at hj
      exact ⟨j + 64, by omega, by rw [hqj]; simp only [pWctx]; bv_omega⟩
  let mEnv := (u64ToLeBytes 0#64).At (pEnvP + 48#64)
  have hmEnv : cell64 (pEnvP + 48#64) 0#64 mEnv := ksCell64_val_at (pEnvP + 48#64) 0#64
  have hdEnv : ∀ q, q ∈ mEnv → ∃ i < 256, q = BitVec.ofNat 64 0x10100 + BitVec.ofNat 64 i := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := (mem_At_iff (u64ToLeBytes 0#64) (pEnvP + 48#64) q).mp hq
    have hlen : (u64ToLeBytes 0#64).length = 8 := rfl; rw [hlen] at hj
    exact ⟨j + 48, by omega, by rw [hqj]; simp only [pEnvP]; bv_omega⟩
  have hJoin : ∀ {m1 m2 : Mem 64} {a1 a2 n1 n2 : Nat} {P1 P2 : Mem 64 → Prop},
      a1 + n1 ≤ a2 → a2 + n2 < 2 ^ 64 →
      P1 m1 → P2 m2 →
      (∀ q, q ∈ m1 → ∃ i < n1, q = BitVec.ofNat 64 a1 + BitVec.ofNat 64 i) →
      (∀ q, q ∈ m2 → ∃ j < n2, q = BitVec.ofNat 64 a2 + BitVec.ofNat 64 j) →
      (P1 ⋆ P2) (m1.union m2) ∧
        ∀ q, q ∈ m1.union m2 →
          ∃ k < (a2 - a1) + n2, q = BitVec.ofNat 64 a1 + BitVec.ofNat 64 k := by
    intro m1 m2 a1 a2 n1 n2 P1 P2 hle hlt hP1 hP2 hm1 hm2
    refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hDisjRange hle hlt hm1 hm2, hP1, hP2⟩, fun q hq => ?_⟩
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
    rcases hq with h1 | h2
    · obtain ⟨i, hi, hqi⟩ := hm1 q h1; exact ⟨i, by omega, hqi⟩
    · obtain ⟨j, hj, hqj⟩ := hm2 q h2
      exact ⟨(a2 - a1) + j, by omega, by rw [hqj]; bv_omega⟩
  have ⟨hm12, hd12⟩ := hJoin (a1 := 0x10000) (a2 := 0x10100) (n1 := 256) (n2 := 256)
    (by decide) (by decide) hmWctx hmEnv hdWctx hdEnv
  have ⟨hm13, hd13⟩ := hJoin (a1 := 0x10000) (a2 := 0x10200) (n1 := 512) (n2 := 256)
    (by decide) (by decide) hm12 hmActx hd12 hdActx
  have ⟨hm14, hd14⟩ := hJoin (a1 := 0x10000) (a2 := 0x10300) (n1 := 768) (n2 := 256)
    (by decide) (by decide) hm13 hmHk hd13 hdHk
  have ⟨hm15, hd15⟩ := hJoin (a1 := 0x10000) (a2 := 0x10400) (n1 := 1024) (n2 := 256)
    (by decide) (by decide) hm14 hmMctx hd14 hdMctx
  have ⟨hm16, _⟩ := hJoin (a1 := 0x10000) (a2 := 0x10500) (n1 := 1280) (n2 := 256)
    (by decide) (by decide) hm15 hmNb hd15 hdNb
  let m0 := ((((mWctx.union mEnv).union mActx).union mHk).union mMctx).union mNb
  have hArr2 : ∀ p a b, array64 p [a, b] = lkSfV2AccelCtxMem p a b := fun p a b => by
    unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc]; rfl
  have hArr4 : ∀ p a b c d, array64 p [a, b, c, d] = lkSfHookCfgMem p a b c d := fun p a b c d => by
    funext mx; apply propext
    unfold lkSfHookCfgMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc]
    constructor <;> (intro h; fperm h)
  have hArr13M : ∀ p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      array64 p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      lkSfModeVCtxMem p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
    intro p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    funext mx; apply propext
    unfold lkSfModeVCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc]
    constructor <;> (intro h; fperm h)
  have hArr13N : ∀ p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      array64 p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      lkSfNativeBinCtxMem p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
    intro p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    funext mx; apply propext
    unfold lkSfNativeBinCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc]
    constructor <;> (intro h; fperm h)
  rw [hArr2, hArr4, hArr13M, hArr13N] at hm16
  refine ⟨m0, ?_⟩
  refine lk_sf_v2_accel_cb_kissat_tier13_null_miss ksWitRo ksTier13NullΓ sfBotCodeSpec
    (S_nb4 := ksTier13NullS4) (S_nb5 := ksTier13NullS5) (S_mv := ksTier13NullS4)
    (mctx := pMctx) (nbCtx := pNb) (hkCfg := pHk) (envP := pEnvP)
    (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun xs m Q X h => by dsimp only [ksTier13NullΓ]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
    (fun xs m Q X h => by
      dsimp only [ksTier13NullΓ]
      rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
    (fun xs m Q X h => by
      dsimp only [ksTier13NullΓ]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact h)
    (fun _ _ hq => hq) (fun _ _ hq => hq)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨emp, by rw [sep_emp]; fperm hm16⟩ ?_
  dsimp only [lkCps, ksTier13NullS5]
  refine ⟨0#32, _, by fperm hm16, ?_⟩
  rw [ite_eq_right (by decide)]
  exact ⟨⟨0#64, 0#64, 0#64, 0#64, 0#64, _, by unfold lkSfV2AccelCtxMem at hm16; fperm hm16⟩,
    rfl, rfl⟩

private def ksAdPostPre1 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]

private def ksAdPostEntPre : List Fn :=
  [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl,
   lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls, lk_sf_v2_check_file_from_empty,
   lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native,
   lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v,
   lk_sf_v2_run_arena_decoded]

private def ksAdPostMid : List Fn :=
  lkSfV2Std3Src_fns ++ ksAdPostEntPre

private def ksAdPostPre3 : List Fn :=
  ksAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len :: ksAdPostMid

private theorem ksAdPost_split_ok :
    lkSfV2AdPost_fns =
      ksAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] ∧
    "lk_sf_v2_builtin_mv_ptr" ∉ (lk_sf_v2_builtin_mv_len :: ksAdPostMid).map Fn.name ∧
    "lk_sf_v2_builtin_mv_len" ∉ ksAdPostMid.map Fn.name := by
  have hRoAcc : lkSfV2NbRoAccessor_fns =
      [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
       lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] := rfl
  have hEnt : lkSfV2EntrySrc_fns =
      ksAdPostEntPre ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := rfl
  have h1 : lkSfV2AdPost_fns =
      ksAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len ::
        (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
    dsimp only [lkSfV2AdPost_fns, ksAdPostPre1]
    rw [hRoAcc]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : lkSfV2AdPost_fns =
      ksAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := by
    rw [h1]; dsimp only [ksAdPostPre3, ksAdPostMid]; rw [hEnt]
    simp only [List.append_assoc, List.cons_append]
  have hndPost : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have hnd := lkSfV2AdLayer_names_nodup
    have hSp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
      simp only [List.append_assoc]
    rw [hSp, List.map_append, List.nodup_append] at hnd
    exact hnd.2.1
  rw [h1, List.map_append, List.nodup_append] at hndPost
  have hndC := hndPost.2.1
  simp only [List.map_cons, List.nodup_cons] at hndC
  have hSubMid : ∀ s ∈ ksAdPostMid.map Fn.name,
      s ∈ (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns).map Fn.name := fun s hs => by
    dsimp only [ksAdPostMid] at hs; rw [hEnt]
    simp only [List.map_append, List.mem_append] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine ⟨h2, fun hm => hndC.1 ?_, fun hm => hndC.2.1 (hSubMid _ hm)⟩
  simp only [List.map_cons, List.mem_cons] at hm ⊢
  exact hm.elim Or.inl (fun h => Or.inr (hSubMid _ h))

private theorem ksLoadVal_ro_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hcell : (cell64 p v ⋆ R) ro.mem) (hdisj : ro.mem.inter m = ∅) :
    loadVal (roLoadMem ro.mem m) i64 p = some v := by
  have h2 : ((cell64 p v ⋆ R) ⋆ Eq m) (roLoadMem ro.mem m) :=
    sep_iff.mpr ⟨ro.mem, m, rfl, hdisj, hcell, rfl⟩
  exact loadVal_cell64 (sep_cast h2 (sep_assoc _ _ _))

private theorem ksShortSlab_arena_reads_zero {m : Mem 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs (v2Std3Abi 0).scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let outPtr := (scrBufs.getD 1 (0#64, [])).1
    (outPtr ≠ 0#64 → ∃ R, (cell64 outPtr 0#64 ⋆ R) m ∧
      ArenaReadsOuts (storeMem m i64 outPtr 0#64) scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0]) ∧
    ArenaReadsOuts m scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] := by
  rcases hscr with ⟨hlen, hget⟩
  have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
  rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
  have hb1 : b1.2 = List.replicate 8 0 := by
    simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 1 (by decide)
  have hb1Eq : b1.2 = encodeU64LE 0 := by rw [hb1]; rfl
  dsimp only [arenaMem] at hm; rw [hb1Eq] at hm
  have hOutMem : (bytes b1.1 (encodeU64LE 0) ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := by
    framecalc
  have hCellEq : bytes b1.1 (encodeU64LE 0) = cell64 b1.1 0#64 := by
    dsimp only [cell64, cell, bytes, encodeU64LE]; rfl
  have hCell0 : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := hCellEq ▸ hOutMem
  have hReads0 : ArenaReadsOuts m [b0, b1] (v2Std3Abi 0).outs #[encodeU64LE 0] :=
    ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) hOutMem)
  refine ⟨fun _ => ⟨arenaMem inBufs ⋆ bytes b0.1 b0.2, hCell0, ?_⟩, hReads0⟩
  have hPost : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2))
      (storeMem m i64 b1.1 0#64) :=
    (store_cell64 0#64 hCell0).2
  exact ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) (hCellEq.symm ▸ hPost))

private theorem ksV2Std3_shortSlab_wp :
    v2Std3ExtractedWpSpec 0 (nativeArenaDom (v2Std3Abi 0) 4096)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  intro ro _ _ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro _ _ _ haMv haMvL _ hRoMem
    ins _ inBufs scrBufs _ hscr _ _ m hm hdisj
  obtain ⟨hSplit2, hnotPtr, hnotLen⟩ := ksAdPost_split_ok
  let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := by
    unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
  have hRoCell : (cell64 mvLenPtr 2018#64 ⋆
      (bytes mvPtr mv_kissat ⋆
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆ Rro)))
      ro.mem := by
    framecalc
  have hMvLenSpec : ∀ (Q0 : Post [i64]), Q0 (2018#64, ()) m →
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) ksAdPostPre3
        "lk_sf_v2_builtin_mv_len" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    have hSp : ksAdPostPre3 =
        (ksAdPostPre1 ++ [lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: ksAdPostMid := by
      dsimp only [ksAdPostPre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_len) hxPre hnotLen ?_
    exact ⟨mvLenPtr, haMvL, 2018#64, ksLoadVal_ro_cell64 hRoCell hdisj, hQ0⟩
  have hMvPtrSpec : ∀ (Q0 : Post [i64]), Q0 (mvPtr, ()) m →
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) ksAdPostPre3
        "lk_sf_v2_builtin_mv_ptr" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    dsimp only [ksAdPostPre3]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_ptr) hxPre hnotPtr ?_
    exact ⟨mvPtr, haMv, hQ0⟩
  have hArenaSpec : ∀ (slabPtr filePtr fileLen : BitVec 64),
      let outPtr := (scrBufs.getD 1 (0#64, [])).1
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) (ksAdPostPre3 ++ [lk_sf_v2_check_arena_native])
        "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64]
        (slabPtr, 0#64, filePtr, fileLen, mvPtr, outPtr, ()) m
        (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (v2Std3Abi 0).outs outs ∧
          rets.1 = 15#64 ∧ outs = #[encodeU64LE 0])
        (fun _ _ _ _ => False) := by
    intro slabPtr filePtr fileLen
    have hOut := ksShortSlab_arena_reads_zero hscr hm
    have hSp : ksAdPostPre3 ++ [lk_sf_v2_check_arena_native] =
        ksAdPostPre3 ++ lk_sf_v2_check_arena_native :: [] := rfl
    rw [hSp]
    refine foldFnEnv_intro_split (f := lk_sf_v2_check_arena_native) hxPre (by simp) ?_
    unfold Func.wpRoInd lk_sf_v2_check_arena_native lk_sf_v2_check_arena_native_body
    rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
    have hAfter : ∀ m0, ArenaReadsOuts m0 scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] →
        _J0 () m0 := by
      intro m0 h0; apply hJ0
      by_cases hsp : slabPtr = 0#64
      · subst hsp; sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
      · sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
    clear hJ0
    by_cases hoh : (scrBufs.getD 1 (0#64, [])).1 = 0#64
    · have hgo := hAfter m hOut.2; clear hAfter; rw [hoh]; sym => fsteps
    · obtain ⟨Roh, hCell, hreads⟩ := hOut.1 hoh
      have hgo := hAfter (storeMem m i64 (scrBufs.getD 1 (0#64, [])).1 0#64) hreads
      clear hAfter; sym => fsteps
  unfold lkSfV2X64CanonΓ
  have hFin : lkSfV2AdPost_fns =
      (ksAdPostPre3 ++ [lk_sf_v2_check_arena_native]) ++ lk_sf_v2_check_single_file_std3 :: [] := by
    rw [hSplit2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hFin]
  refine foldFnEnv_intro_split (f := lk_sf_v2_check_single_file_std3) hxPre (by simp) ?_
  have hLenZero : BitVec.ofNat 64 (scrBufs.getD 0 (0#64, [])).2.length = 0#64 := by
    rcases hscr with ⟨hlen, hget⟩
    have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
    rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
    have hb0 : b0.2 = List.replicate 0 0 := by
      simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 0 (by decide)
    simp [hb0]
  have hMvLen2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
      (ksAdPostPre3 ++ [lk_sf_v2_check_arena_native])
      "lk_sf_v2_builtin_mv_len" [] [i64] () m (fun r m' => r = (2018#64, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    have hnot : "lk_sf_v2_builtin_mv_len" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
    rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
    exact hMvLenSpec _ ⟨rfl, rfl⟩
  have hMvPtr2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
      (ksAdPostPre3 ++ [lk_sf_v2_check_arena_native])
      "lk_sf_v2_builtin_mv_ptr" [] [i64] () m (fun r m' => r = (mvPtr, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    have hnot : "lk_sf_v2_builtin_mv_ptr" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
    rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
    exact hMvPtrSpec _ ⟨rfl, rfl⟩
  dsimp only [v2Std3Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg]
  rw [hLenZero]
  unfold Func.wpRoInd lk_sf_v2_check_single_file_std3 lk_sf_v2_check_single_file_std3_body
  sym => fsteps; ftactic =>
    refine ⟨_, _, hMvLen2, ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨mvL, ⟨⟩⟩ m1 ⟨heqL, rfl⟩
    cases heqL
    sym => fsteps; ftactic =>
      refine ⟨_, _, hMvPtr2, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨mvP, ⟨⟩⟩ m2 ⟨heqP, rfl⟩
      cases heqP
      sym => fsteps; ftactic =>
        refine ⟨_, _, hArenaSpec _ _ _, ?_, fun _ _ _ _ h => h.elim⟩
        intro rets m' hret; exact hret

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Real
x86-64 Kissat Soundness Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies ALL `6` pillars (6 exact conjuncts!) on the REAL compiled `1,345`-fn, `670 KB`,
`8 MiB`-stack x86-64 binary `lkSfV2KissatX64Img` with **ZERO hypotheses**:
1. Real `lkSfV2KissatX64Built lkSfV2KissatX64Img` + extracted `.data.rel.ro`
   `lk_sf_native_bin_table` & `.rodata` `mv_kissat` (`2,018 B`) at `baseAddr = 2^63` +
   `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit`,
2. Live `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain` (`lk_sf_v2_accel_cb`) + ALL `4/4` compiled
   `lk_sf_v2_ad_*` adapters in `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec` (`M = 0, fl = 128`),
3. Simultaneous arbitrary-circuit UNSAT + SAT `bvSolveVerifiedBin` soundness on concrete UNSAT
   `kissatUnsatBA` (`rcu = 20`, `kissatUnsatExpr.Unsat`) AND concrete SAT `ksSatBA`
   (`¬ kissatSatExpr.Unsat`, `rcs ≠ 20`, `rcu ≠ rcs`), PLUS `m4_no_constant_stub_faithful_bvSolve`,
4. `WFStd3CastB (fun k => k ≤ 8)` + `MR 147` `V2Nb5EnvPinnedFaithfulB8` (`envV2Nb5Kissat`) +
   `m4ArbNb5WhnfRules` 19-rule `ValidQbe3WhnfRulesCastB`, `IsDefEqCastB` conservativity, 5-part
   `EnvModel boundedHierarchy8`, AND `¬ ∃ t, HasTypeCastB ... (.const stdFalseName [])`,
5. Dynamic 12-pin `mv_kissat_cic` (`workCap = 8192, stubRet = 20`) + empty-env pin miss +
   `lkenvPinWit8K` 12-pin pass + `evalNativeBinRc = 20` + live `Amd64.Native.byteSemRoRel8M`
   `Spec` + non-vacuity (`¬ Spec ... False`) + existential `Returns` on `lkSfV2KissatX64Img`,
6. Direct MR 194 new-definition & theorem witnesses: `SfNativeBinTableExactMem` +
   `sfNativeBinTableExactMem_to_mem` extracted from REAL `lkSfV2KissatX64Img` `.data.rel.ro` at
   `baseAddr = 2^63`, concrete `0`-hyp `lk_sf_v2_accel_cb_kissat_tier13_null_miss` execution
   (`sbaH = 0, pm = 0`, `0` `hJitExec`), AND concrete `lkEnvCovPinsCacheSound`! -/
theorem lkSfV2KissatSoundX64_zero_hyp_witness :
    -- 1. Real 1,345-fn 670 KB 8 MiB-stack x86-64 binary + `.data.rel.ro` & `.rodata` at 2^63:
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
      ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (Rro : Mem 64 → Prop),
        ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
        ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
        mv_kissat.length = 2018 ∧
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem) ∧
    -- 2. Live `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain` + ALL 4/4 compiled `lk_sf_v2_ad_*`
    --    in `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec` (`M = 0, fl = 128`):
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ksWitRo 0x80000240#64 [i64, i64, i64, i64] [i64]
        (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
        (fun _ _ _ _ => False) ∧
      (let Ψlive := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ksWitRo
       let K := kBudget 0 128 6 0 + 1
       let Γr : Env := fun g a b xs m Q _ =>
         lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
       sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ksWitRo)
         (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
           (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ksWitRo)
         0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
         (Γr "lk_tc_check" [i64, i64, i64] [i64])
         (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
         (Γr "lk_tc_is_prop" [i64, i64] [i32])
         (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]))) ∧
    -- 3. Simultaneous concrete UNSAT (`= 20`, `Unsat`) + SAT (`≠ 20`, `¬ Unsat`) circuits
    --    on `bvSolveVerifiedBin` + impossibility of any constant stub:
    ((∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            kissatUnsatBA kissatFuelBA (zeroByteArray kissatWorkCap8K))
        (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
            ksSatBA kissatFuelBA (zeroByteArray kissatWorkCap8K)),
        let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu
        let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          ksSatBA kissatFuelBA kissatWorkCap8K hwps
        NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
          kissatWorkCap8K rcu ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ksSatBA kissatFuelBA
          kissatWorkCap8K rcs ∧
        rcu = 20 ∧ kissatUnsatExpr.Unsat ∧ ¬ kissatSatExpr.Unsat ∧ rcs ≠ 20 ∧ rcu ≠ rcs) ∧
      (¬ ∃ c : UInt64, ∀ (b0 b1 : ByteArray) (workCap : Nat)
        (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap)),
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
          b0 b1 workCap hwp = c)) ∧
    -- 4. `WFStd3CastB` + `MR 147` `V2Nb5EnvPinnedFaithfulB8` + `m4ArbNb5WhnfRules` 19-rule
    --    validity, `IsDefEqCastB` conservativity, 5-part `EnvModel boundedHierarchy8`, & `False`:
    (let R5 : VDefEq → Prop :=
       m4ArbNb5WhnfRules lkV2EvalNbName lkV2NbWpName v2KissatNbCodec
         [bvSolveVerifiedBin] budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat
     V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      (∃ budSub8 bud8,
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat9ModeV ocKissat10) ∧
      ∃ oc5,
        WFStd3CastB (fun k => k ≤ 8) budV2Nb5Kissat8 budV2Nb5Kissat8 envV2Nb5Kissat oc5 ∧
        ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat oc5 R5 ∧
        (∀ U v0 Γ e1 e2 A,
          IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules budV2Nb5Kissat8 R5)
            (envV2Nb5Kissat.addDefEqs R5) oc5 U v0 Γ e1 e2 A →
          IsDefEqCastB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat oc5 U v0 Γ e1 e2 A) ∧
        (∃ M : ConstInterp boundedHierarchy8,
          EnvModel boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
            (envV2Nb5Kissat.addDefEqs R5) M ∧
          HasAllStdHooks boundedHierarchy8 (envV2Nb5Kissat.addDefEqs R5) M ∧
          DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
            (envV2Nb5Kissat.addDefEqs R5) M ∧
          OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules budV2Nb5Kissat8 R5)
            (envV2Nb5Kissat.addDefEqs R5) M oc5) ∧
        (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules budV2Nb5Kissat8 R5)
          (envV2Nb5Kissat.addDefEqs R5) oc5 0 (fun _ => 0) [] t (.const stdFalseName []))) ∧
    -- 5. Dynamic 12-pin `mv_kissat_cic` (`workCap = 8192, stubRet = 20`) + empty-env pin miss +
    --    live `Amd64.Native.byteSemRoRel8M` `Spec` + non-vacuity + `Returns` on X64 image:
    ((¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap8K 20)) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20) ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
      lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
      (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ _ => False)) ∧
      (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) ∧
    -- 6. Direct MR 194 new-definition & theorem witnesses (`SfNativeBinTableExactMem`,
    --    `lk_sf_v2_accel_cb_kissat_tier13_null_miss`, and `lkEnvCovPinsCacheSound`):
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     (∃ (tblPtr : BitVec 64) (R : Mem 64 → Prop),
        ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tblPtr ⋆ R) ro.mem ∧
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ R) ro.mem) ∧
      (∃ m0 : Mem 64,
        Func.wpRoInd ksWitRo ksTier13NullΓ sfBotCodeSpec lk_sf_v2_accel_cb.body
          (0x100#64, 0x10000#64, 0x200#64, 0x10200#64, ()) m0
          (fun (r, ()) m' => r = 0#64 ∧ m' = m0) (fun _ _ _ _ => False)) ∧
      lkEnvCovPinsCacheSound ({} : LkEnv) 0x1000#64 0x2000#64 0#64 [] [] ∅) := by
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hRo := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  have hRoExtract := rodataMemAt_extract_v2NativeBinTable_and_builtinMv hRo.2.1
  have hFnSpec := (lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit).1
  have ⟨hspec8M, _⟩ := lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M (slabLen := 0)
    (maxBytes := 4096) (Q := fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])
    (by decide) (fun ro hconf hAddrs _ _ => ksV2Std3_shortSlab_wp ro hconf hAddrs)
  have hdom0 : nativeArenaDom (v2Std3Abi 0) 4096 #[[]] = true := by decide
  obtain ⟨obs0, hobs0, hrc0, houts0⟩ := RoCodeImage.total_of_spec hspec8M hdom0
  have hNonVac8M : ¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ _ => False) := fun hF => RoCodeImage.post_of_returns hF hdom0 hobs0
  have hFitU : kissatUnsatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hu : kissatUnsatBA.size = 168 := by
      change kissatUnsatProgBytes.length = 168; exact kissatUnsatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hu, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  have hFitS : ksSatBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have hs : ksSatBA.size = 104 := by
      change kissatSatProgBytes.length = 104; exact kissatSatProgBytes_length
    have hf : kissatFuelBA.size = 8 := rfl
    rw [hs, hf]; unfold kissatWorkCap8K qbe3MaxBytes; decide
  obtain ⟨hwpu, hallu⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    kissatUnsatBA kissatFuelBA kissatWorkCap8K hFitU
  obtain ⟨hwps, halls⟩ := m4_bvSolve_arbCircuit_exact_and_unsat
    ksSatBA kissatFuelBA kissatWorkCap8K hFitS
  obtain ⟨hsiu, _, _, h20u, _⟩ := hallu hwpu
  obtain ⟨hsis, _, _, _, hsats⟩ := halls hwps
  have hrcu20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu = 20 :=
    evalNativeBinRc_eq_of_alignedSlabIndep bvSolve_kissatUnsat_alignedSlabIndep_20 hwpu
  have hUnsatDer : kissatUnsatExpr.Unsat := (h20u hrcu20).2 kissatUnsatExpr ksUnsatBA_parse
  have hrcsNe20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      ksSatBA kissatFuelBA kissatWorkCap8K hwps ≠ 20 :=
    (hsats kissatSatExpr ksSatBA_parse kissatSatExpr_not_unsat).1
  have hrcNe : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      kissatUnsatBA kissatFuelBA kissatWorkCap8K hwpu ≠
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      ksSatBA kissatFuelBA kissatWorkCap8K hwps := fun heq => hrcsNe20 (heq.symm.trans hrcu20)
  obtain ⟨hEmp8, _, _, _, _, _, hDecCic, _, _, ⟨hPass8, _, _, _⟩,
    ⟨hPf147, hEval20⟩, ⟨_, _, hObs0⟩⟩ := nv_univV2PinDyn_zero_hyp
  obtain ⟨budSub8, bud8, hwf9, _⟩ := hObs0
  obtain ⟨oc5, hwf5⟩ := wfStd3B_to_wfStd3CastB nv_envV2Nb5Kissat_wfStd3B8
  have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := oc5) hPf147).2
  have hFalse5 : envV2Nb5Kissat.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    nv_envV2Nb5Kissat_wfStd3B8_ext.2.1.1 _ _
      (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_false)
  have ⟨hCons5, hMod5, hNoF5⟩ :=
    wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwf5 hV5 hFalse5
  obtain ⟨tblEx, Rex, hTblExAddr, hTblExMem⟩ := ksX64_rodata_extract_exactTable hRo.2.1
  have hCacheWit : lkEnvCovPinsCacheSound ({} : LkEnv) 0x1000#64 0x2000#64 0#64 [] [] ∅ := by
    intro qi _ _ _ hF _ _ _ _ _
    obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp hF
    have hmem1 : (0x1000#64 : BitVec 64) + 32#64 ∈ m1 := by
      rw [← h1, mem_At_iff]
      exact ⟨0, by simp [Ty.bytes], by bv_omega⟩
    have hmem0 : (0x1000#64 : BitVec 64) + 32#64 ∈ (∅ : Mem 64) := by
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hmem1
    simp at hmem0
  refine ⟨⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hFnSpec, hRoExtract⟩,
    ⟨lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null ksWitRo rfl,
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ksWitRo
       (lkSfV2X64_kissatAccelCodeSpec_mono ksWitRo) (fun _ _ _ _ _ _ _ h => h) ksWitRo_adOpsMatch⟩,
    ⟨⟨hwpu, hwps, hsiu, hsis, hrcu20, hUnsatDer, kissatSatExpr_not_unsat,
      hrcsNe20, hrcNe⟩, m4_no_constant_stub_faithful_bvSolve⟩,
    ⟨hPf147, ⟨budSub8, bud8, hwf9⟩, ⟨oc5, hwf5, hV5, hCons5, hMod5, hNoF5⟩⟩,
    ⟨hEmp8, hPass8, hDecCic.2.2, hEval20, hspec8M, hNonVac8M, ⟨obs0, hobs0, hrc0, houts0⟩⟩,
    ⟨⟨tblEx, Rex, hTblExAddr, hTblExMem,
      sep_mono (fun _ hx => sfNativeBinTableExactMem_to_mem hx) hTblExMem⟩,
     ksTier13_null_miss_witness, hCacheWit⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2KissatSoundX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2KissatSoundX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2X64_kissatAccelCb_live_sound
  , ``lkSfV2X64_kissatTryReduceAccelGated_live_sound
  , ``lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
  , ``lkSfV2X64_kissat_addDecl_nonInd_sound
  , ``lkSfV2KissatSoundX64_zero_hyp_witness ]

#assert_std3 lkSfV2X64_kissatAccelCb_live_sound
#assert_std3 lkSfV2X64_kissatTryReduceAccelGated_live_sound
#assert_std3 lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
#assert_std3 lkSfV2X64_kissat_addDecl_nonInd_sound
#assert_std3 lkSfV2KissatSoundX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2KissatSoundX64Test
