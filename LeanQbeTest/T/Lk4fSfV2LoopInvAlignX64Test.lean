/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignDecode
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatNb5
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatAd4
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 V2 Loop Invariant Alignment — Gap A + Gap C + Gap B Domain Closure on
`lkSfV2KissatX64Img` (`Lk4fSfV2LoopInvAlignX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **Gap C End-to-End Closure on Real `1,345`-fn `8 MiB` `lkSfV2KissatX64Img`
   (`lkSfV2X64_ad4_mvKissat_live_Γ1b_uncond`):**
   - Discharges ALL `4` real compiled Mode-V Kissat V2 TC adapters (`lk_sf_v2_ad_{check,
     ensure_sort,is_prop,is_def_eq}`) directly into real `lkSfV2AdCodeSpec` over
     `v2AdMvKissatRunMem` — matching `lkSfV2ModeVBlkInv` 1:1 on real `mv_kissat`
     (`roH = pm = cw = 0#64` in BOTH `blk + 296#64` and `blk + 504#64`, `shWords = [csH]`,
     arbitrary `(mvEnv, mvTc.envVer)` including `(0#64, 0#64)` from `lk_tc_state_init(blk, rt,
     0, 0)`!),
   - **ZERO `hJitExec`, ZERO `hRoGnd`, ZERO `hPmGnd`, ZERO `hΓ1b`, ZERO `hCacheWfBridge`,
     ZERO `hCbMiss`, ZERO `hNb5Safe`**!
2. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
   Master Witness (`lkSfV2LoopInvAlignX64_zero_hyp_witness`):**
   - Jointly certifies Gap B symbolic domain habitability on real `mv_kissat` and `bs_kissat*`
     (`sfLkmvNoTag13 mv_kissat = true`, `sfLksfNoTag13 bs_kissat = true`,
     `sfLksfNoTag13 bs_kissat_prelude = true`, `sfLksfNoTag13 bs_kissat_cic = true`,
     `sfLksfNoTag13 bs_kissat_bad_hdr = true`,
     `lkSfV2SingleFileStd3NoMDataDom (1024*1024) (8*1024*1024) #[bs_kissat] = true`,
     `sfLksfNoTag13 sfStreamDefP0 = true`, `sfLksfNoTag13 sfStreamBadSort = true`),
     Gap A `v2AlignEnvInv` empty, AND `hDecMvRo` + `v2Mr128CacheExitBridge` on real
     `lkSfV2KissatX64Img`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2LoopInvAlignX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.State TypeChecker.Proofs TypeChecker.EngineProofs
open Accel.Hook.Spec
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.ConcreteWitnesses
open SingleFile.FullWpCanon SingleFile.FullWpDecode
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open SingleFile.UnivV2AccelSoundTop (SfV2AdOpsRoMatch)
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (lkSfV2AdTc_fns sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivV2AccelSoundBase
open SingleFile.UnivTcCacheExitBase
open SingleFile.UnivV2SimpleIndSafeTop
open SingleFile.UnivV2DecMvRoTop
open SingleFile.UnivV2CapstoneMemSafe
open SingleFile.UnivV2LoopInvAlignState
open SingleFile.UnivV2LoopInvAlignDecode
open SingleFile.UnivV2LoopInvAlignKissatCb
open SingleFile.UnivV2LoopInvAlignKissatNb5
open SingleFile.UnivV2LoopInvAlignKissatAd4
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2LoopInvAlignX64Test"

/-! ## 1. Gap-C Exact 1:1 Mode-V Kissat ALL-4 V2 TC Adapters on Real `lkSfV2KissatX64Img` -/

/-- **Unconditional `0`-`hJitExec`, `0`-`hΓ1b`, `0`-`hCacheWfBridge`, `0`-`hCbMiss`, `0`-`hNb5Safe`
ALL-4 Mode-V Kissat V2 TC Adapters on Real `lkSfV2KissatX64Img`
(`lkSfV2X64_ad4_mvKissat_live_Γ1b_uncond`):**
matches `lkSfV2ModeVBlkInv` 1:1 on real `mv_kissat` (`roH = pm = cw = 0#64` in BOTH `blk + 296#64`
and `blk + 504#64`, `shWords = [csH]`, arbitrary `(mvEnv, mvTc.envVer)` including `(0#64, 0#64)`!),
directly discharging ALL `4` real compiled V2 TC adapters in `lkSfV2AdCodeSpec`! -/
theorem lkSfV2X64_ad4_mvKissat_live_Γ1b_uncond
    (ro : RoState) (Ψ_inner : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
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
    (hChk : Γbase.Has "lk_tc_check" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro pCb [i64, i64, i64, i64] [i64] xs m Q X) :
    let ΨAd := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    let run := v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      ΨAd pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      ΨAd pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      ΨAd pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      ΨAd pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 7864320 := by decide
  obtain ⟨_, _, hLeCode⟩ := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
  have hM1 : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_self
  have hM2 : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hM3 : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM4 : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  have hSig : ∀ {g as bs xs m Q X},
      sfV2AdTcEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro) g as bs xs m Q X →
      (g = "lk_sf_v2_ad_check" → lk_sf_v2_ad_check.as = as ∧ lk_sf_v2_ad_check.rs = bs) ∧
      (g = "lk_sf_v2_ad_ensure_sort" →
        lk_sf_v2_ad_ensure_sort.as = as ∧ lk_sf_v2_ad_ensure_sort.rs = bs) ∧
      (g = "lk_sf_v2_ad_is_prop" →
        lk_sf_v2_ad_is_prop.as = as ∧ lk_sf_v2_ad_is_prop.rs = bs) ∧
      (g = "lk_sf_v2_ad_is_def_eq" →
        lk_sf_v2_ad_is_def_eq.as = as ∧ lk_sf_v2_ad_is_def_eq.rs = bs) := by
    intro g as bs xs m Q X h
    unfold sfV2AdTcEnv lkSfV2AdTc_fns at h
    dsimp only [lkSfV2AdCbSrc_fns, List.cons_append, List.nil_append, foldFnEnv, List.foldl,
      extendFnEnv] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_is_prop.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_ensure_sort.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_check" = lk_sf_v2_ad_check.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_ensure_sort" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_ensure_sort" ≠ lk_sf_v2_ad_is_prop.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_ensure_sort" = lk_sf_v2_ad_ensure_sort.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_is_prop" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_is_prop" = lk_sf_v2_ad_is_prop.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_left (by decide : "lk_sf_v2_ad_is_def_eq" = lk_sf_v2_ad_is_def_eq.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
  exact v2AdMvKissat_4adapters_Γ1b_uncond lkSfV2TcX64BudgetApi ro Ψ_inner
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    Γbase hxb hΨM (lkSfV2X64_kissatAccelCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h) hΓ₀_in hΨNb
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit (rt := rt) (blk := blk) (envRaw := envRaw)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    hB hCb0 hCb
    fun {g as bs p xs m Q X} hgp hAdCall => by
      rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).1 rfl
        exact hLeCode lk_sf_v2_ad_check hM1 hAd.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.1 rfl
        exact hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.2.1 rfl
        exact hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.2.2 rfl
        exact hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 xs m Q X hAdCall

/-! ## 2. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Loop Invariant Alignment Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies with **ZERO hypotheses**:
1. **Gap B1-A Symbolic Domain Habitability on Real `mv_kissat` & `bs_kissat*`**:
   `sfLkmvNoTag13 mv_kissat = true`, `sfLksfNoTag13 bs_kissat = true`,
   `sfLksfNoTag13 bs_kissat_prelude = true`, `sfLksfNoTag13 bs_kissat_cic = true`,
   `sfLksfNoTag13 bs_kissat_bad_hdr = true`,
   `lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) (8 * 1024 * 1024) #[bs_kissat] = true`,
   `sfLksfNoTag13 ConcreteWitnesses.sfStreamDefP0 = true`, and
   `sfLksfNoTag13 ConcreteWitnesses.sfStreamBadSort = true`!
2. **Gap A Initial Loop Invariant Habitability**:
   `v2AlignEnvInv (LkHeapMap.empty, AllocMap.empty) 0x20000#64 LkDecodeEnvData.empty`!
3. **Real `1,345`-fn `lkSfV2KissatX64Img` `hDecMvRo` + `v2Mr128CacheExitBridge` Witness**
   (via `sfCanonΓL1_has_decode_mode_v_blob_ro` and `lk_sf_v2_capstone_mem_safe_zero_hyp`)! -/
theorem lkSfV2LoopInvAlignX64_zero_hyp_witness :
    sfLkmvNoTag13 mv_kissat = true ∧
    sfLksfNoTag13 bs_kissat = true ∧
    sfLksfNoTag13 bs_kissat_prelude = true ∧
    sfLksfNoTag13 bs_kissat_cic = true ∧
    sfLksfNoTag13 bs_kissat_bad_hdr = true ∧
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) (8 * 1024 * 1024) #[bs_kissat] = true ∧
    sfLksfNoTag13 sfStreamDefP0 = true ∧
    sfLksfNoTag13 sfStreamBadSort = true ∧
    v2AlignEnvInv (LkHeapMap.empty, AllocMap.empty) 0x20000#64 LkDecodeEnvData.empty ∧
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) ∧
     v2Mr128CacheExitBridge 0x10000#64 0#64) := by
  refine ⟨sfLkmvNoTag13_mv_kissat, sfLksfNoTag13_bs_kissat, sfLksfNoTag13_bs_kissat_prelude,
   sfLksfNoTag13_bs_kissat_cic, sfLksfNoTag13_bs_kissat_bad_hdr,
   lkSfV2SingleFileStd3NoMDataDom_bs_kissat, sfLksfNoTag13_defP0, sfLksfNoTag13_badSort,
   v2AlignEnvInv_empty (LkHeapMap.empty, AllocMap.empty) 0x20000#64 (by decide), ?_,
   lk_sf_v2_capstone_mem_safe_zero_hyp.2⟩
  exact sfCanonΓL1_has_decode_mode_v_blob_ro _ UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2LoopInvAlignX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2LoopInvAlignX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2X64_ad4_mvKissat_live_Γ1b_uncond
#assert_std3 lkSfV2LoopInvAlignX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2LoopInvAlignX64Test
