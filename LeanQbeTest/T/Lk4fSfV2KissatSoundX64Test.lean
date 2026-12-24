/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb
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

Instantiates the `0`-`hCb`, `0`-`hJitExec`, `0`-`hΓ1b`, `0`-global-pin Kissat & native execution
soundness theorems directly on the **REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack
x86-64 binary `lkSfV2KissatX64Img`**:
1. **`lkSfV2X64_kissatAccelCb_live_sound`**: live 3-tier compiled `lk_sf_v2_accel_cb` soundness on
   `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `0` budget hyps, `0` `hJitExec`, `0` global
   pin assumptions, live Tier-2 `bv_solve_bytes_buf` via `lkSfNativeBinsCodeSpec ro
   [bvSolveVerifiedBin]`, returning `V2KissatLiveNb5Hit` on every hit!).
2. **`lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed`**: `0`-`hCb`, `0`-`hJitExec`,
   `0`-`hΓ1b` master soundness directly on `lkSfV2X64CanonΓ`, `lkSfV2AdCodeSpec`,
   `lkSfV2AccelCodeSpec`, and `lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]` — exporting ALL `7`
   TC entries in BOTH `Γrec` and `lkSfV2X64CanonΓ ro`, ALL `4/4` compiled `lk_sf_v2_ad_*` adapters,
   unconditional `bvSolveVerifiedBin` `ModuleOk`, AND dynamic `PinPass →
   m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound` (UNSAT + SAT simultaneously!).
3. **`lkSfV2X64_kissat_addDecl_nonInd_sound`**: `0`-`hCb`, `0`-`hJitExec`, `0`-`hB` non-inductive
   `lk_env_add_decl` soundness directly on `lkSfV2X64CanonDeps` + `lkSfV2TcX64BudgetApi`!
4. **`lkSfV2KissatSoundX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   compile-time `#eval`-verified `0`-hypothesis constructive witness exercising the real x86-64
   Kissat soundness stack (`lkSfV2KissatX64Img`, `Amd64.Native.byteSemRoRel8M`, `8 MiB`
   `FnSpecGen`, `lkSfV2X64CanonΓ`, `lkSfV2AdCodeSpec`, `lkSfV2AccelCodeSpec`, `WFStd3CastB`,
   simultaneous UNSAT `kissatUnsatBA` `= 20` + SAT `kissatSatBA` `≠ 20` circuits on
   `bvSolveVerifiedBin`, `m4ArbNb5WhnfRules` 19-rule conservativity + `EnvModel` + `False`
   consistency, `mv_kissat_cic` 12-pin pass, and `m4_no_constant_stub_faithful_bvSolve`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2KissatSoundX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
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
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Hook.Spec
open SingleFile SingleFile.Kernel SingleFile.KernelV2 SingleFile.SimpleInductV2
open SingleFile.ByteSemBridge SingleFile.ConcreteWitnesses SingleFile.FullWpCanon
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
open SingleFile.UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicCastEnv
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
open SingleFile.UnivV2KissatSoundCb
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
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

/-! ## 1. Real `8 MiB` x86-64 Live 3-Tier Kissat `lk_sf_v2_accel_cb` Dynamic Soundness -/

/-- **Real `8 MiB` x86-64 Live Kissat `lk_sf_v2_accel_cb` Dynamic Soundness
(`lkSfV2X64_kissatAccelCb_live_sound`):**
instantiates `lkSfV2AccelCb_kissat_live_sound` directly on real compiled `8 MiB` x86-64
`lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤
7864320`, **ZERO `hB`, ZERO `hJitExec`, ZERO `V2ModeVJitExecSound`, ZERO global pin assumptions!**):
- Tier 1 (`sbaH = 0#64`) & Tier 3 (`pm = 0#64`): immediate zero-mutation miss (`r = 0#64`),
- Tier 2 (`lk_sf_v2_native_bin5_cb`): live verified Kissat `bv_solve_bytes_buf` via
  `lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]`, dynamically proving `V2KissatLiveNb5Hit`
  (dynamic `LkEnvPinsMatch`, exact `evalNativeBinRc`, `NativeBinAlignedSlabIndep`, UNSAT
  `rc = 20 → prog.Unsat`, AND SAT `¬ prog.Unsat → rc ≠ 20`) on every hit! -/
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

/-! ## 2. Real `1,345`-Fn `lkSfV2X64CanonΓ` Zero-`hCb` Master & `lk_env_add_decl` Soundness -/

/-- **Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ`) Zero-`hCb`, Zero-`hJitExec`,
Zero-`hΓ1b` Dynamic Master Soundness + Simultaneous M4 UNSAT & SAT Arbitrary-Circuit Soundness:**
constructively discharges `hCb` directly into
`Lk4fSfV2PinDynX64Api.lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128` AND pairs it
with dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`! -/
theorem lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hHooks0 : cfg.base.hooks = 0#64)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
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
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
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
  have ⟨h1, h2, h3, h4, h5, h6⟩ :=
    lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128 (PinPass := PinPass) ro cfg hΨM hΨLe
      hmE (sfV2Kissat_plain_hCb cfg hHooks0) hs hdI hdE hAd
  refine ⟨h1, h2, h3, h4, h5, h6, fun hPin => ?_⟩
  obtain ⟨hF4, hPF5⟩ := hPinToNb45 hPin
  exact m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound hwfCast hFalse hF4 hPF5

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

/-- **Real `8 MiB` x86-64 Zero-`hCb`, Zero-`hB`, Zero-`hJitExec` Non-Inductive `lk_env_add_decl`
Soundness (`lkSfV2X64_kissat_addDecl_nonInd_sound`):**
instantiates `sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound` directly on `lkSfV2X64CanonDeps` +
`lkSfV2TcX64BudgetApi` (`M = 0, fl = 128`, `0` budget hypotheses)! -/
theorem lkSfV2X64_kissat_addDecl_nonInd_sound
    {Frame : Type} (Ψexec : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : Env.AddDeclProofs.CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {Ψ_tc : CodeSpecEnv} (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (lkSfV2X64CanonΨ1b Ψexec ro))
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
        cfg.base.hooks = 0#64 ∧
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
      (fun _ _ _ _ => False) :=
  sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    ksX64_tcScc_sub_budgetMod Ψexec ro Ψ_ad hxb hΨm hL1 (fun _ _ _ _ _ _ _ h => h) hΨtcM hΨtcLe
    (by decide) hShortNm hGd hΨM hΨA hM0 hA0 hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl
    addrs hAdRo hZone3 hOk0Ax hLvlB hmE hNonEmpty hDet hCfgOf hBridge hPre0 hPre3

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

private def ksSatBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray

private theorem ksSatBA_parse : BVProg.parse ksSatBA.data.toList = some kissatSatExpr :=
  kissatSatProgBytes_parse

private theorem ksUnsatBA_parse : BVProg.parse kissatUnsatBA.data.toList = some kissatUnsatExpr :=
  kissatUnsatProgBytes_parse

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
jointly certifies ALL `6` pillars on the REAL compiled `1,345`-fn, `670 KB`, `8 MiB`-stack
x86-64 binary `lkSfV2KissatX64Img` with **ZERO hypotheses**:
1. Real `lkSfV2KissatX64Built lkSfV2KissatX64Img` + extracted `.data.rel.ro`
   `lk_sf_native_bin_table` & `.rodata` `mv_kissat` (`2,018 B`) at `baseAddr = 2^63` +
   `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit`,
2. Live `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain` (`lk_sf_v2_accel_cb`) + ALL `4/4` compiled
   `lk_sf_v2_ad_*` adapters in `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec` (`M = 0, fl = 128`),
3. Simultaneous arbitrary-circuit UNSAT + SAT `bvSolveVerifiedBin` soundness on concrete UNSAT
   `kissatUnsatBA` (`rcu = 20`, `kissatUnsatExpr.Unsat`) AND concrete SAT `ksSatBA`
   (`¬ kissatSatExpr.Unsat`, `rcs ≠ 20`, `rcu ≠ rcs`), PLUS `m4_no_constant_stub_faithful_bvSolve`,
4. `WFStd3CastB (fun k => k ≤ 8)` + `MR 147` `V2Nb5EnvPinnedFaithfulB8` (`envV2Nb5Kissat`) +
   `m4ArbNb5WhnfRules` 19-rule `ValidQbe3WhnfRulesCastB` + `IsDefEqCastB` conservativity + 5-part
   `EnvModel boundedHierarchy8` + `¬ ∃ t, HasTypeCastB ... False`,
5. Dynamic 12-pin `mv_kissat_cic` (`workCap = 8192, stubRet = 20`) + empty-env pin miss +
   `lkenvPinWit8K` 12-pin pass + `evalNativeBinRc = 20` + `Amd64.Native.byteSemRoRel8M`
   `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M` realizability! -/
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
    --    conservativity, 5-part `EnvModel boundedHierarchy8`, & `False` consistency:
    (V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      ∃ budSub8 bud8,
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat9ModeV ocKissat10 ∧
        ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat
          (fun _ _ _ _ _ _ => False)
          (m4ArbNb5WhnfRules lkV2EvalNbName lkV2NbWpName v2KissatNbCodec
            [bvSolveVerifiedBin] budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat)) ∧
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
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) := by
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
  have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := fun _ _ _ _ _ _ => False) hPf147).2
  refine ⟨⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hFnSpec, hRoExtract⟩,
    ⟨lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null ksWitRo rfl,
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ksWitRo
       (lkSfV2X64_kissatAccelCodeSpec_mono ksWitRo) (fun _ _ _ _ _ _ _ h => h) ksWitRo_adOpsMatch⟩,
    ⟨⟨hwpu, hwps, hsiu, hsis, hrcu20, hUnsatDer, kissatSatExpr_not_unsat,
      hrcsNe20, hrcNe⟩, m4_no_constant_stub_faithful_bvSolve⟩,
    ⟨hPf147, budSub8, bud8, hwf9, hV5⟩,
    ⟨hEmp8, hPass8, hDecCic.2.2, hEval20, hspec8M, hNonVac8M, ⟨obs0, hobs0, hrc0, houts0⟩⟩⟩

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
  , ``lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
  , ``lkSfV2X64_kissat_addDecl_nonInd_sound
  , ``lkSfV2KissatSoundX64_zero_hyp_witness ]

#assert_std3 lkSfV2X64_kissatAccelCb_live_sound
#assert_std3 lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128_closed
#assert_std3 lkSfV2X64_kissat_addDecl_nonInd_sound
#assert_std3 lkSfV2KissatSoundX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2KissatSoundX64Test
