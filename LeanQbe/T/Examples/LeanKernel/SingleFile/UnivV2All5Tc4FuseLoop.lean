/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 + 0-Obstruction TC4 Fusion — Shard 3a: Unified 2-Phase Mode-V Full-CIC + All-5 Loop
  (`SingleFile/UnivV2All5Tc4FuseLoop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports **`v2All5Tc4Fuse_checkFileModeVWithJit_sound`**, running the 2-phase aligned Mode-V
declaration loop over ANY `v2All5Tc4FuseStream ds = true` stream (`nonIndPrefix ++ indQuotSuffix`):
- **Phase 1 (`nonIndPrefix`):** maintains `oc = False`, `v2All5Tc4FuseMetaInv bud env`
  (`V2NonIndGEnvState`, `SfBudDownClosed`, `DefEqsApp/Const/SortInv`), `SfBudAll3ArityOk`,
  `SfBudAll3DefEqOk`, `SfQuotUvarsOk`, `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`,
  `lkenv.find? "Eq" = none ∧ lkenv.find? "Nonempty" = none ∧ lkenv.quotInit = false`, `ed.ver`
  monotonic version tracking, and `td`/`mvTc` cache staleness — finishing directly in
  **`SfStreamSoundFullCicCastB8 ds`** when `ds` has no inductives!
- **Phase 2 (`indQuotSuffix`):** on the first `.inductDecl`, seamlessly transitions to the
  inductive+quotient phase (keeping `SfDeclLoopInvCastB` + `LkEnvContainsDecl ∧ VEnvContainsDecl`
  across ALL prior Phase-1 AND subsequent Phase-2 declarations!), finishing in
  **`SfStreamSoundDeclContainsCastB8 ds`**!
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
    throwError "SingleFile.UnivV2All5Tc4FuseLoop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseLoop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti NativeBinWpCore
  NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivDeclStepTotalSafeBase (sfSafeEnvInv_empty sfSafeTcInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep
open UnivV2DriverWpLoop hiding lkSfV2AccelCtxMem
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec)
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsEnvAll_to_conj
  v2ObsCodeSpecMono v2ObsCodeSpecAll v2Obs_foldFnEnv_postMono v2Obs_foldFnEnv_all
  v2Obs_envXFree_to_xMono)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2GrandFusionAll UnivV2GrandFusionStd3Gate UnivV2GrandFusionLoop
open UnivV2GrandFusionAlignBase
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2All5Tc4FuseWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Phase-2 & 2-Phase Aligned Declaration Loops -/

private theorem fl_phase2_loop_run
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hSafeAt : (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
    (hDeclsPM : v2ObsEnvPostMono (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hDeclsConj : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPreDeclsWf : ∀ f ∈ lkSfV2AdPostPreDeclsHooks, f.Wf)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext ext0 : AllocMap} {mTbl mOut mSlSt : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {rest : Bag} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP2 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hPostP2 : SfStreamSoundDeclContainsCastB8 ds → PostS ds)
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hdOSl : mOut.inter mSlSt = ∅)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hAfterLoop : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap → (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) :
    ∀ (idx : Nat) (rem : List (BitVec 64)),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      (ds.drop idx).all v2All5Tc4FusePhase2Decl = true →
      ∀ (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap → (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        m_i.inter ro.mem = ∅ →
        SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hDrop hIdxLe _ H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud oc lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i _ hLoopInv_i hCont_i hm_i
    have hGe : dPtrs.length ≤ idx := by
      have h := congrArg List.length hDrop; simp at h; omega
    have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
    have hStreamSnd : SfStreamSoundDeclContainsCastB8 ds :=
      ⟨budSub, bud, oc, lkenv, env, hLoopInv_i.1, hLoopInv_i.2.1, hLoopInv_i.2.2.1,
       hLoopInv_i.2.2.2.1, fun hF => wfStd3CastB_consistent_bounded hLoopInv_i.1 hF,
       fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i (fun _ => hPostP2 hStreamSnd)
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hDrop hIdxLe hP2All H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud oc lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i hLoopInv_i hCont_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hdPEq : dP = dPtrs[idx]'hIdxLt := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).1
    have hTlEq : tl = dPtrs.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).2
    have hNdNe : nDecls ≠ 0#64 := fun h => by
      have : dPtrs.length = 0 := by simpa [h] using hLenP
      omega
    obtain ⟨_, Ra, hmArr⟩ := hArrOut hNdNe
    have hmCell : ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) dP ⋆ Rd) m_i := by
      obtain ⟨Rc, hmC⟩ := gfa_array64_get_cell hIdxLt hmArr; rw [← hdPEq] at hmC
      rcases hBlk_i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hmH_i⟩
      have hO : ∃ Ro, (Eq mOut ⋆ Ro) m_i := by
        have h1 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH_i) (by fperm hm_i)
        have h2 : Eq (mOut.union mSlSt) = (Eq mOut ⋆ Eq mSlSt) := by
          funext mx; apply propext; constructor
          · intro h; exact sep_iff.mpr ⟨mOut, mSlSt, h, hdOSl, rfl, rfl⟩
          · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
        rw [h2] at h1; exact ⟨_, by fperm h1⟩
      obtain ⟨Ro, hO⟩ := hO
      exact ⟨_, by have hC := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmC) hO; fperm hC⟩
    refine ⟨hmCell, ?_⟩
    obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt; rw [← hdPEq] at hDNe hDLive0
    have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ gfa_decls_pos hIdxLt (hdPEq ▸ hDNe))
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    have hDLive : LiveDeclIn H_i dP (ds[idx]'hDsLt) :=
      liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
    rw [List.drop_eq_getElem_cons hDsLt, List.all_cons, Bool.and_eq_true] at hP2All
    let Q_safe : Post [i32] := fun (rc, ()) m_j =>
      ∃ (H_j : LkHeapMap) (ext_j : AllocMap) (ex_j hBag_j : Bag)
        (ed_j : LkDecodeEnvData) (td_j : LkDecodeTcStateData) (mH_j : Mem 64),
        LkHeapLeOn (HeapReach H_i (rcSupp rest)) H_i H_j ∧
        v2AlignEnvInv (H_j, ext_j) envRaw ed_j ∧ v2AlignTcInv (H_j, ext_j) stRaw envRaw td_j ∧
        v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))) ∧
        LkMpzAllocClosedOn H_j (rcSupp rest) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_j, ext_j) hBag_j mH_j ∧
        v2ExtFramedSplit ext_j 0#64 stRaw envRaw ed_j td_j (Eq mH_j) ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → ext_j q = some c) ∧
        (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
          ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j
    have hSafeStep : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun r m_j => m_j.inter ro.mem = ∅ ∧ Q_safe r m_j) (fun _ _ _ _ => False) :=
      v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclsHooks hPreDeclsWf
        _ _ _ _ _ _ _ hdisj_i
        (hSafeAt _ m_i Q_safe (fun _ _ _ _ => False)
          (v2AlignMvDeclStepSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe
            hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe
            hDNe hEnv_i hTc_i hInv_i hDLive hRootD hCl_i hBlk_i hSp_i hm_i
            fun rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩))
    have hSoundStep := hDeclSoundP2 dP (ds[idx]'hDsLt) budSub bud oc lkenv env H_i H_s ext_i
      ex_i hBag_i ed_i td_i mH_i m_i (List.getElem_mem hDsLt) hP2All.1 hDNe hDLive hRootD hEnv_i
      hTc_i hInv_i hCl_i hBlk_i hSp_i hLoopInv_i hm_i
    refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
      (hDeclsConj hSafeStep hSoundStep)
    rintro ⟨rc, ⟨⟩⟩ m_j
      ⟨⟨hdisj_j, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
        hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hSnd_j⟩
    have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
    have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
    have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
      fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
    dsimp only; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrc)
        hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
    · rw [ite_eq_right hrc]
      obtain ⟨budSub', bud', oc', lkenv', env', H_s', F_s', hwf', htr', hal', hleE', hCL', hCV',
        hCore'⟩ := hSnd_j (Classical.not_not.mp hrc)
      have hLoopInv_j := gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal'
        (Spec.VEnv.le_trans hLoopInv_i.2.2.2.1 hleE') hCore'
      have hCont_j : ∀ d ∈ ds.take (idx + 1),
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d := by
        intro d hd
        rw [List.take_succ_eq_append_getElem hDsLt, List.mem_append, List.mem_singleton] at hd
        rcases hd with hOld | rfl
        · obtain ⟨hCLo, hCVo⟩ := hCont_i d hOld
          exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hLoopInv_i.2.1 hleE' hal' hCLo,
            vEnvContainsDecl_mono_le hleE' hCVo⟩
        · exact ⟨hCL', hCV'⟩
      exact ih (idx + 1) hTlEq (by omega) hP2All.2 H_j H_s' ext_j ex_j hBag_j ed_j td_j mH_j m_j
        budSub' bud' oc' lkenv' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j
        hEnvK_j hdisj_j hLoopInv_j hCont_j hm_j

private theorem fl_phase1_loop_run
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hSafeAt : (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
    (hDeclsPM : v2ObsEnvPostMono (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hDeclsConj : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPreDeclsWf : ∀ f ∈ lkSfV2AdPostPreDeclsHooks, f.Wf)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext ext0 : AllocMap} {mTbl mOut mSlSt : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {rest : Bag} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP1 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap)
        (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      tcBound8NonIndDecl d = true → (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
      v2All5Tc4FuseMetaInv bud env →
      SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
      v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
        lkenv.quotInit = false) →
      v2TdClearedOrStale envRaw ed_i td_i →
      v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
            (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
            v2All5Tc4FuseMetaInv bud' env' ∧
            SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
            v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
            (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
              lkenv'.quotInit = false) ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
            (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
              (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
            (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
            (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
              (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
              LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
              (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
              (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
                mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
        (fun _ _ _ _ => False))
    (hDeclSoundP2 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hSwitch : (∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
      (SfStreamSoundDeclContainsCastB8 ds → PostS ds))
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64) (hdOSl : mOut.inter mSlSt = ∅)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hAfterLoop : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap → (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) :
    ∀ (idx : Nat) (rem : List (BitVec 64)),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      v2All5Tc4FuseStream (ds.drop idx) = true →
      ∀ (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap → (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        m_i.inter ro.mem = ∅ →
        SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
        v2All5Tc4FuseMetaInv bud env →
        SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
        v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
        (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
          lkenv.quotInit = false) →
        ed_i.ver.toNat ≤ 2 * idx →
        v2TdClearedOrStale envRaw ed_i td_i →
        v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hDrop hIdxLe _ H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i _ hLoopInv_i _ hBud_i _ hQUv_i
      _ _ _ _ _ _ hCont_i hm_i
    have hGe : dPtrs.length ≤ idx := by
      have h := congrArg List.length hDrop; simp at h; omega
    have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
    have hMod := wfStd3CastB_model_exists_cast boundedHierarchy8 hLoopInv_i.1
    have hStreamSnd : SfStreamSoundFullCicCastB8 ds :=
      ⟨budSub, bud, (fun _ _ _ _ _ _ => False), lkenv, env, hLoopInv_i.1,
       sfBudAll3ArityOk_to_budAll3Ok hQUv_i hBud_i, hLoopInv_i.2.1, hLoopInv_i.2.2.1,
       hLoopInv_i.2.2.2.1, (let ⟨_, _, _, M, hM, _, hHk, hDf, h1c⟩ := hMod; ⟨M, hM, hHk, hDf, h1c⟩),
       fun hF => wfStd3CastB_consistent_bounded hLoopInv_i.1 hF,
       fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i (fun _ => hPostP1 hStreamSnd)
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hDrop hIdxLe hStr H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i hLoopInv_i hMeta_i
      hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i hNoEqNe_i hVerBound_i hTdStale_i hMvStale_i
      hCont_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    rw [List.drop_eq_getElem_cons hDsLt] at hStr
    cases hDk : ds[idx]'hDsLt with
    | inductDecl lps np_i tys isU =>
      rcases hSwitch with hNoInd | hPostP2
      · exact False.elim (hNoInd (ds[idx]'hDsLt) (List.getElem_mem hDsLt) lps np_i tys isU hDk)
      · rw [hDk] at hStr; dsimp only [v2All5Tc4FuseStream] at hStr
        have hP2All : (ds.drop idx).all v2All5Tc4FusePhase2Decl = true := by
          rw [List.drop_eq_getElem_cons hDsLt, hDk, List.all_cons, Bool.and_eq_true]
          exact ⟨rfl, hStr⟩
        exact fl_phase2_loop_run api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hSafeAt hDeclsPM
          hDeclsConj hPresΓ0 hPresΨad hPreDeclsWf hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP
          hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hDeclSoundP2 hPostP2 hrtNe hLenP hLenD
          hdOSl hArrOut hDecls hDeclsInRest hAfterLoop idx (dP :: tl) hDrop hIdxLe hP2All H_i H_s
          ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud (fun _ _ _ _ _ _ => False) lkenv env
          hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i hLoopInv_i hCont_i
          hm_i
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      have hNiD : ∀ lps np0 tys iu, ds[idx]'hDsLt ≠ .inductDecl lps np0 tys iu := fun _ _ _ _ h =>
        by rw [hDk] at h; cases h
      have hStrSplit : tcBound8NonIndDecl (ds[idx]'hDsLt) = true ∧
          v2All5Tc4FuseStream (ds.drop (idx + 1)) = true := by
        rw [hDk] at hStr ⊢; simp only [v2All5Tc4FuseStream, Bool.and_eq_true] at hStr; exact hStr
      have hdPEq : dP = dPtrs[idx]'hIdxLt := by
        have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).1
      have hTlEq : tl = dPtrs.drop (idx + 1) := by
        have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).2
      have hNdNe : nDecls ≠ 0#64 := fun h => by
        have : dPtrs.length = 0 := by simpa [h] using hLenP
        omega
      obtain ⟨_, Ra, hmArr⟩ := hArrOut hNdNe
      have hmCell : ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) dP ⋆ Rd) m_i := by
        obtain ⟨Rc, hmC⟩ := gfa_array64_get_cell hIdxLt hmArr; rw [← hdPEq] at hmC
        rcases hBlk_i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            hmH_i⟩
        have hO : ∃ Ro, (Eq mOut ⋆ Ro) m_i := by
          have h1 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH_i) (by fperm hm_i)
          have h2 : Eq (mOut.union mSlSt) = (Eq mOut ⋆ Eq mSlSt) := by
            funext mx; apply propext; constructor
            · intro h; exact sep_iff.mpr ⟨mOut, mSlSt, h, hdOSl, rfl, rfl⟩
            · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
          rw [h2] at h1; exact ⟨_, by fperm h1⟩
        obtain ⟨Ro, hO⟩ := hO
        exact ⟨_, by have hC := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmC) hO; fperm hC⟩
      refine ⟨hmCell, ?_⟩
      obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt; rw [← hdPEq] at hDNe hDLive0
      have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ gfa_decls_pos hIdxLt (hdPEq ▸ hDNe))
      have hDLive : LiveDeclIn H_i dP (ds[idx]'hDsLt) :=
        liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
      let Q_safe : Post [i32] := fun (rc, ()) m_j =>
        ∃ (H_j : LkHeapMap) (ext_j : AllocMap) (ex_j hBag_j : Bag)
          (ed_j : LkDecodeEnvData) (td_j : LkDecodeTcStateData) (mH_j : Mem 64),
          LkHeapLeOn (HeapReach H_i (rcSupp rest)) H_i H_j ∧
          v2AlignEnvInv (H_j, ext_j) envRaw ed_j ∧ v2AlignTcInv (H_j, ext_j) stRaw envRaw td_j ∧
          v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))) ∧
          LkMpzAllocClosedOn H_j (rcSupp rest) ∧
          v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
            (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
            (H_j, ext_j) hBag_j mH_j ∧
          v2ExtFramedSplit ext_j 0#64 stRaw envRaw ed_j td_j (Eq mH_j) ∧
          (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → ext_j q = some c) ∧
          (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
            ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j
      have hSafeStep : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks "lk_sf_v2_check_decl_hooks"
          [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
          (fun r m_j => m_j.inter ro.mem = ∅ ∧ Q_safe r m_j) (fun _ _ _ _ => False) :=
        v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclsHooks hPreDeclsWf
          _ _ _ _ _ _ _ hdisj_i
          (hSafeAt _ m_i Q_safe (fun _ _ _ _ => False)
            (v2AlignMvDeclStepSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe
              hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe
              hDNe hEnv_i hTc_i hInv_i hDLive hRootD hCl_i hBlk_i hSp_i hm_i
              fun rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
                ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩))
      have hSoundStep := hDeclSoundP1 dP (ds[idx]'hDsLt) budSub bud lkenv env H_i H_s ext_i
        ex_i hBag_i ed_i td_i mH_i m_i hStrSplit.1 hNiD hDNe hDLive hRootD hEnv_i hTc_i hInv_i
        hCl_i hBlk_i hSp_i hdisj_i hLoopInv_i hMeta_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i
        hNoEqNe_i hTdStale_i hMvStale_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hSoundStep)
      rintro ⟨rc, ⟨⟩⟩ m_j
        ⟨⟨hdisj_j, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
          hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hSnd_j⟩
      have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
      have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
      have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
        fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
      dsimp only; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc]
        exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrc)
          hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
      · rw [ite_eq_right hrc]
        obtain ⟨budSub', bud', lkenv', env', H_s', F_s', hwf', hMeta', hBud', hBudDe', hQUv',
          hNoSh', hLkNi', hNoEqNe', htr', hal', hleE', hCL', hCV', hCore', ⟨ver', Rv, hRv, hBump⟩,
          ⟨Rtd, hRtd⟩, ⟨H_m, ext_m, mvEnv_m, mvTc_m, Rmv, hInvM, hTcM, hmMvM, hSm⟩⟩ :=
          hSnd_j (Classical.not_not.mp hrc)
        have hLoopInv_j := gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal'
          (Spec.VEnv.le_trans hLoopInv_i.2.2.2.1 hleE') hCore'
        have hVerEq_j : ed_j.ver = ver' := by
          have hEd_j : ∃ Red, (ed_j.mem (H_j, ext_j) envRaw ⋆ Red) m_j := ⟨_, by fperm hm_j⟩
          obtain ⟨Red, hEd_j⟩ := hEd_j; obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEd_j
          have hV' : ∃ Rv2, (cell64 (envRaw + 40#64) ed_j.ver ⋆ Rv2) m_j := by
            unfold LkDecodeEnvData.mem at hE; by_cases hes : ed_j.es = 0#64
            · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
              have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
            · rw [ite_eq_right hes] at hE; cases htk : ed_j.tokEs with
              | none => rw [htk] at hE; exact False.elim hE
              | some _ => rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                          have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
          obtain ⟨Rv2, hRv2⟩ := hV'
          exact Option.some.inj ((loadVal_cell64 hRv2).symm.trans (loadVal_cell64 hRv))
        have hVerStep : ed_i.ver.toNat < ed_j.ver.toNat ∧ ed_j.ver.toNat ≤ 2 * (idx + 1) := by
          have hLt64 : ed_i.ver.toNat + 2 < 2 ^ 64 := by omega
          rcases hVerEq_j ▸ hBump with h1 | h2
          · rw [h1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [h2, BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hTdVer_j : td_j.envVer = lkTcEnvVerTag envRaw ed_i.ver := by
          have hTd1 : ∃ R1, (cell64 (stRaw + 208#64) td_j.envVer ⋆ R1) m_j := by
            have h0 : (td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆
                (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆ ed_j.mem (H_j, ext_j) envRaw ⋆
                  Eq mH_j)) m_j := by fperm hm_j
            unfold LkDecodeTcStateData.mem at h0; exact ⟨_, by fperm h0⟩
          obtain ⟨R1, hR1⟩ := hTd1
          exact Option.some.inj ((loadVal_cell64 hR1).symm.trans (loadVal_cell64 hRtd))
        have hTdStale_j : v2TdClearedOrStale envRaw ed_j td_j :=
          Or.inr ⟨ed_i.ver.toNat, hVerStep.1, by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hTdVer_j⟩
        have hMvStale_j : v2MvBlkCacheClearedOrStale envRaw blk rt ed_j H_j ext_j mH_j := by
          have hInvJ := UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv (by fperm hm_j)
            hInv_j.1.2.2.2.2.2.1
          rcases hBlk_j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            mvEnv_j, mvTc_j, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, hMvTc_j, hmH_j⟩
          have hmH_mj : (Eq mH_j ⋆ (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
              ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw)) m_j := by
            fperm hm_j
          have hLiftJ := sep_mono (P := Eq mH_j) (fun _ he => he ▸ hmH_j) hmH_mj
          obtain ⟨hMvEnvEq, hMvVerEq, hMvEmpTr, _⟩ :=
            tc_sameMem_tcState_transfer hInvM hInvJ hTcM hMvTc_j.1 hmMvM (by fperm hLiftJ)
          refine ⟨mvEnv_j, mvTc_j, _, hMvTc_j.1, by fperm hmH_j, ?_⟩
          rcases hSm with hNe | (hE0 | ⟨v0, hv0, hEq⟩) | hVeq
          · exact Or.inl (hMvEnvEq ▸ hNe)
          · exact Or.inr (Or.inl (hMvEmpTr hE0))
          · exact Or.inr (Or.inr ⟨v0, Nat.lt_trans hv0 hVerStep.1, hMvVerEq ▸ hEq⟩)
          · exact Or.inr (Or.inr ⟨ed_i.ver.toNat, hVerStep.1, by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hMvVerEq ▸ hVeq⟩)
        have hCont_j : ∀ d ∈ ds.take (idx + 1),
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d := by
          intro d hd
          rw [List.take_succ_eq_append_getElem hDsLt, List.mem_append, List.mem_singleton] at hd
          rcases hd with hOld | rfl
          · obtain ⟨hCLo, hCVo⟩ := hCont_i d hOld
            exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hLoopInv_i.2.1 hleE' hal' hCLo,
              vEnvContainsDecl_mono_le hleE' hCVo⟩
          · exact ⟨hCL', hCV'⟩
        exact ih (idx + 1) hTlEq (by omega) hStrSplit.2 H_j H_s' ext_j ex_j hBag_j ed_j td_j mH_j
          m_j budSub' bud' lkenv' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j
          hEnvK_j hdisj_j hLoopInv_j hMeta' hBud' hBudDe' hQUv' hNoSh' hLkNi' hNoEqNe' hVerStep.2
          hTdStale_j hMvStale_j hCont_j hm_j

private theorem fl_free_stRaw_post
    {rt blk envRaw stRaw pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap stCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ds : List LkDecl} {PostS : List LkDecl → Prop} {H : LkHeapMap}
    {ext ext0 : AllocMap} {rest : Bag} {mOut : Mem 64} {Q : Post [i32]}
    (hStNe : stRaw ≠ 0#64) (h216 : 216 ≤ stCap)
    (hQ : ∀ rc H' ext' ex' hBag' ed' mH' m', (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' → v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mH') m' →
      Q (rc, ()) m')
    (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
    (ed' : LkDecodeEnvData) (mH' mX : Mem 64) (hSnd : rc = 0#32 → PostS ds)
    (hle' : LkHeapLeOn (HeapReach H (rcSupp rest)) H H')
    (hEnv' : v2AlignEnvInv (H', ext') envRaw ed')
    (hInv' : v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))))
    (hCl' : LkMpzAllocClosedOn H' (rcSupp rest))
    (hBlk' : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H', ext') hBag' mH')
    (hSp' : ∀ q c, ext' q = some c → q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
      q ∈ mH')
    (hStE' : ext' stRaw = some stCap) (hEnvK' : ∀ c, ext envRaw = some c → ext' envRaw = some c)
    (hmX : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw stCap ⋆
      ed'.mem (H', ext') envRaw ⋆ Eq mH') mX) :
    lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
  have hFrF : LkExtFramed (ext'.erase stRaw) (ed'.mem (H', ext') envRaw ⋆ Eq mH') := by
    intro q c hq mx hmx
    have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    rw [AllocMap.erase_ne _ hne] at hq
    rcases hSp' q c hq with rfl | rfl | ⟨hne', rfl⟩ | hH
    · exact absurd rfl hne
    · exact sep_mem_of_left hmx fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left hmx fun _ h => gfa_env_es_mem hne' h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH' ⋆ _) mx) fun _ he => he ▸ hH
  have hStNotH : stRaw ∉ mH' := fun hIn => by
    obtain ⟨mR, mH0, _, hd, hR, hH0⟩ := sep_iff.mp (by fperm hmX :
      (region stRaw stCap ⋆ (Eq mH' ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw))) mX)
    have h0 : stRaw ∈ mR.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hH0 fun _ he => he ▸ hIn⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hStNotEnv : stRaw ≠ envRaw ∧ (ed'.es ≠ 0#64 → stRaw ≠ ed'.es) := by
    obtain ⟨mR, mE0, _, hd, hR, hE0⟩ := sep_iff.mp (by fperm hmX :
      (region stRaw stCap ⋆ (ed'.mem (H', ext') envRaw ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH'))) mX)
    refine ⟨fun he => ?_, fun hne' he => ?_⟩
    · have h0 : stRaw ∈ mR.inter mE0 := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR,
          sep_mem_of_left hE0 fun _ h => he ▸ dl_env_mem_base h⟩
      rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
    · have h0 : stRaw ∈ mR.inter mE0 := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR,
          sep_mem_of_left hE0 fun _ h => he ▸ gfa_env_es_mem hne' h⟩
      rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  refine lkTwoZoneExt_free_buf hStNe (by omega) hStE' hFrF (by fperm hmX) fun mEnd hmEnd => ?_
  have hmEnd' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext'.erase stRaw) ⋆
      ed'.mem (H', ext'.erase stRaw) envRaw ⋆ Eq mH') mEnd := by
    have h1 := ed'.preserve
      (R := LkTwoZoneExtInv rt H' LkPersistMap.empty (ext'.erase stRaw) ⋆ Eq mH')
      (st := (H', ext')) (st' := (H', ext'.erase stRaw))
      (fun _ _ hne hl =>
        ⟨by dsimp only; rw [AllocMap.erase_ne _ (hStNotEnv.2 hne).symm]; exact hl.1, hl.2⟩)
      (by fperm hmEnd)
    fperm h1
  exact hQ rc H' (ext'.erase stRaw) ex' hBag' ed' mH' mEnd hSnd hle' hEnv' hInv' hCl'
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H') (fun q c hq hqc => by
      rw [AllocMap.erase_ne ext' (fun he => by subst he; exact hStNotH hq)]; exact hqc) hBlk')
    (fun q c hq => by
      have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq; exact (hSp' q c hq).resolve_left hne)
    (fun c hc => by rw [AllocMap.erase_ne _ hStNotEnv.1.symm]; exact hEnvK' c hc) hmEnd'

private theorem fl_checkDeclsHooks_sound
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mTbl mOut : Mem 64}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {mH m : Mem 64} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP1 : ∀ (stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap)
        (ext_i ext_out : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (mOut_i mH_i m_i : Mem 64),
      tcBound8NonIndDecl d = true → (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
      v2All5Tc4FuseMetaInv bud env →
      SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
      v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
        lkenv.quotInit = false) →
      v2TdClearedOrStale envRaw ed_i td_i →
      v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
            (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
            v2All5Tc4FuseMetaInv bud' env' ∧
            SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
            v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
            (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
              lkenv'.quotInit = false) ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
            (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
              (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
            (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
            (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
              (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
              LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
              (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
              (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
                mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
        (fun _ _ _ _ => False))
    (hDeclSoundP2 : ∀ (stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i ext_out : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mOut_i mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hStrAll : v2All5Tc4FuseStream ds = true)
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hSwitch : (∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
      (SfStreamSoundDeclContainsCastB8 ds → PostS ds))
    (hrtNe : rt ≠ 0#64) (hEnvNe : envRaw ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hInv : v2HeapInv H (bagAdd ex (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag rest))))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd ex
      (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag rest)))))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH)
    (hMvZero : ∃ mvTc Rmv, (∀ q, 0 < mvTc.bag q → 0 < hBag q) ∧
      v2AlignTcInv (H, ext) blk 0#64 mvTc ∧ (mvTc.mem (H, ext) blk rt 0#64 0#64 ⋆ Rmv) mH)
    (hSp : ∀ q c, ext q = some c → q = envRaw ∨ q ∈ mH)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      LkDecodeEnvData.empty.mem (H, ext) envRaw ⋆ Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (mH' m' : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆
        Eq mH') m' → Q (rc, ()) m') :
    lkSfCheckDeclsHooksSpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
      (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
      (rt, 0#64, envRaw, declsPtr, nDecls, blk + 400#64, ()) m Q (fun _ _ _ _ => False) := by
  let ed := LkDecodeEnvData.empty
  have hEnv : v2AlignEnvInv (H, ext) envRaw ed :=
    ⟨sfSafeEnvInv_empty (H, ext) envRaw hEnvNe, fun _ _ h => by cases h⟩
  have hSp0 : ∀ q c, ext q = some c → q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ q ∈ mH :=
    fun q c hq => (hSp q c hq).imp id Or.inr
  have hClR : LkMpzAllocClosedOn H (rcSupp rest) :=
    gfa_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hClAll
  have hSafeAt := gfa_safeAtDecls ro Ψ_ad hxb hL1 hL1Ro hShortNm hGd
  have hPreDeclsWf : ∀ f ∈ lkSfV2AdPostPreDeclsHooks, f.Wf := fun f hf =>
    lkSfV2AdLayer_fns_wf f (by
      have hSp' : lkSfV2AdLayer_fns =
          lkSfV2AdPreFns ++ (lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3) := by
        dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPreFns, lkSfV2AdPostPreDeclsHooks,
          lkSfV2EntrySrc_fns, List.drop]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hSp']; exact List.mem_append_right _ (List.mem_append_left _ hf))
  let Γ_decls := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks
  have hDeclsPM : v2ObsEnvPostMono Γ_decls :=
    v2Obs_foldFnEnv_postMono hM0 lkSfV2AdPostPreDeclsHooks
  have hDeclsConj : v2ObsEnvConj Γ_decls :=
    v2ObsEnvAll_to_conj hDeclsPM
      (v2Obs_foldFnEnv_all hΨAdM hΨAdA hM0 (v2Obs_envXFree_to_xMono hxb) hA0
        lkSfV2AdPostPreDeclsHooks hPreDeclsWf)
  dsimp only [lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnvNe⟩)]
  obtain ⟨Rup, hmUp⟩ := LkDecodeEnvData.upEnv_zero (by fperm hm : (ed.mem (H, ext) envRaw ⋆ _) m)
  refine ⟨0#64, Rup, hmUp, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hbad : nDecls ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hbad]
    exact hQ 13#32 H ext ex hBag ed mH m (fun h => by cases h) (LkHeapLeOn.refl _ H) hEnv hInv
      hClR hBlk hSp0 (fun _ h => h) hm
  rw [ite_eq_right hbad]
  refine ⟨hdisj, lkTwoZoneExt_malloc_buf (by fperm hm) fun stRaw m1 hres hdisj1 => ?_⟩
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨stCap, hStNe, _, h216, _, _, _, hFitSt, hStNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext ex hBag ed mH m1 (fun h => by cases h) (LkHeapLeOn.refl _ H) hEnv hInv
      hClR hBlk hSp0 (fun _ h => h) (by fperm hm1)
  dsimp only; rw [ite_eq_right hStNe]; rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at h216
  let ext1 := ext.insert stRaw stCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ stRaw := fun he => by rw [he, hStNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hEnv1 : v2AlignEnvInv (H, ext1) envRaw ed :=
    v2AlignEnvInv_mono hEnv hInv.1.1 (LkHeapLeOn.refl _ H)
  have hBlk1 := dl_mvBlkMem_mono (LkHeapLeOn.refl _ H) (fun q c _ h => hKeep1 q c h) hBlk
  have hSp1 : ∀ q c, ext1 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ q ∈ mH := fun q c hq => by
    by_cases hqs : q = stRaw; · exact Or.inl hqs
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqs] at hq; exact Or.inr (hSp0 q c hq)
  have hm1a := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
    (by omega) (by omega) (by fperm hm1 : (region stRaw stCap ⋆ _) m1)
  have hm1b : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
      (ed.mem (H, ext1) envRaw ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) m1 := by
    have hE := LkDecodeEnvData.preserve (st' := (H, ext1))
      (fun _ tk _ hl => ⟨hKeep1 _ tk hl.1, hl.2⟩)
      (by fperm hm1a : (ed.mem (H, ext) envRaw ⋆ _) m1)
    fperm hE
  obtain ⟨mEd1, mRest1, huEd1, hdEd1, hmEd1, hmRest1⟩ := sep_iff.mp (by fperm hm1b :
    (ed.mem (H, ext1) envRaw ⋆ _) m1)
  have hEdVer : ∃ mEdRest, (cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) mEd1 := by
    unfold LkDecodeEnvData.mem at hmEd1; simp only [ed, LkDecodeEnvData.empty] at hmEd1
    have h0 := hmEd1.2.2; unfold lkEnvFullMem lkEnvStructMem at h0
    obtain ⟨mC, mR, hu, hd, hC, _⟩ := sep_iff.mp (by fperm h0 : (cell64 (envRaw + 40#64) 0#64 ⋆
      _) mEd1)
    exact ⟨mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩⟩
  obtain ⟨mEdRest, hmEdVer⟩ := hEdVer
  have hEdRepack : ∀ mx, (cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) mx → mx = mEd1 := by
    intro mx hmx
    obtain ⟨mC1, mR1, hu1, _, hC1, hR1⟩ := sep_iff.mp hmEdVer
    obtain ⟨mC2, mR2, hu2, _, hC2, hR2⟩ := sep_iff.mp hmx
    subst hR1; subst hR2; rw [← hu2, ← hu1, hC2.symm.trans hC1]
  have hm1c : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
      (cell64 (envRaw + 40#64) ed.ver ⋆ (Eq mEdRest ⋆ region (stRaw + 216#64) (stCap - 216) ⋆
        Eq mH))) m1 := by
    have h0 := sep_iff.mpr ⟨mEd1, mRest1, huEd1, hdEd1, hmEdVer, hmRest1⟩; fperm h0
  have hFr1 : LkExtFramed ext1 (region stRaw 216 ⋆
      (cell64 (envRaw + 40#64) ed.ver ⋆ (Eq mEdRest ⋆ region (stRaw + 216#64) (stCap - 216) ⋆
        Eq mH))) := by
    intro q c hqc mx hmx
    have hmxEd : (region stRaw 216 ⋆ ed.mem (H, ext1) envRaw ⋆ Eq mH ⋆
        region (stRaw + 216#64) (stCap - 216)) mx := by
      obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hmx :
        ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆
          (region stRaw 216 ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) mx)
      have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', hEdRepack mE' hE' ▸ hmEd1, hR'⟩; fperm h0
    rcases hSp1 q c hqc with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmxEd : (ed.mem (H, ext1) q ⋆ _) mx)
        fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmxEd : (ed.mem (H, ext1) envRaw ⋆ _) mx)
        fun _ h => gfa_env_es_mem hne h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hH
  have hFreeSt := fl_free_stRaw_post hStNe h216 hQ
  refine ⟨hdisj1, lkTwoZoneExt_tcStateInit hStNe (Or.inr ⟨_, rfl⟩) hFr1 hInv
    hClAll hm1c
    (fun H' m2 hle' hInv' hCl' hm2 _ => by
      dsimp only; rw [ite_eq_left rfl]
      have hm2Ed : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region stRaw stCap ⋆
          ed.mem (H', ext1) envRaw ⋆ Eq mH) m2 := by
        obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hm2 :
          ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆
            (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
             region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) m2)
        have h1 := sep_iff.mpr ⟨mE', mR', hu', hd', hEdRepack mE' hE' ▸ hmEd1, hR'⟩
        have h2 := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (by omega) (by fperm h1)
        rw [show 216 + (stCap - 216) = stCap by omega] at h2
        have h3 := sep_mono (P := ed.mem (H, ext1) envRaw)
          (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeEnvData_preserve_on
            (stA := (H, ext1)) (stB := (H', ext1)) hx fun _ _ _ _ h => h) (by fperm h2)
        fperm h3
      have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' := hle'.anti fun _ =>
        heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' := hle'.anti fun _ =>
        heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      have hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H' := hle'.anti fun _ =>
        heapReach_mono_roots fun q hq => by
          dsimp only [ed, LkDecodeEnvData.empty, rcSupp, bagEmpty, bagAdd] at hq ⊢; omega
      exact hFreeSt 15#32 H' ext1 ex hBag ed mH m2 (fun h => by cases h) hleR
        (v2AlignEnvInv_mono hEnv1 hInv'.1.1 hleE) hInv'
        (gfa_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hCl')
        (dl_mvBlkMem_mono hleH (fun _ _ _ h => h) hBlk1) hSp1 (AllocMap.insert_self _ _ _)
        (fun c hc => hKeep1 envRaw c hc) hm2Ed)
    fun nm H2 m2 _ hle2 _ hTc2 hInv2 _ hm2 hdisj2 => ?_⟩
  let td0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ed.ver)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 := hle2.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH2 : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H2 := hle2.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleE2 : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H2 := hle2.anti fun _ =>
    heapReach_mono_roots fun q hq => by
      dsimp only [ed, LkDecodeEnvData.empty, rcSupp, bagEmpty, bagAdd] at hq ⊢; omega
  have hEnv2 : v2AlignEnvInv (H2, ext1) envRaw ed :=
    v2AlignEnvInv_mono hEnv1 hInv2.1.1 hleE2
  have hBlk2 := dl_mvBlkMem_mono hleH2 (fun _ _ _ h => h) hBlk1
  have hInv2' : v2HeapInv H2 (bagAdd ex (bagAdd ed.bag (bagAdd td0.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [ed, LkDecodeEnvData.empty, bagEmpty, td0, bagAdd]; omega) hInv2
  have hm2Full : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ ed.mem (H2, ext1) envRaw ⋆
      td0.mem (H2, ext1) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
      region (stRaw + 216#64) (stCap - 216)) m2 := by
    obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hm2 :
      ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ td0.mem (H2, ext1) stRaw rt 0#64 envRaw ⋆
         region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) m2)
    have h1 := sep_iff.mpr ⟨mE', mR', hu', hd', hEdRepack mE' hE' ▸ hmEd1, hR'⟩
    have h2 := sep_mono (P := ed.mem (H, ext1) envRaw)
      (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeEnvData_preserve_on
        (stA := (H, ext1)) (stB := (H2, ext1)) hx fun _ _ _ _ h => h) (by fperm h1)
    fperm h2
  obtain ⟨mSlSt, mRemSl, huSl, hdSl, hmSlSt, hmRemSl⟩ := sep_iff.mp (by fperm hm2Full :
    (region (stRaw + 216#64) (stCap - 216) ⋆ _) m2)
  obtain ⟨mH_0, mRemH0, huH0, _, hEqH0, _⟩ := sep_iff.mp (by fperm hmRemSl : (Eq mH ⋆ _) mRemSl)
  subst hEqH0
  have ⟨mHCore, mOut0, huHO, _, hEqO0⟩ : ∃ (mHCore mOut0 : Mem 64),
      mHCore.union mOut0 = mH ∧ mHCore.inter mOut0 = ∅ ∧ mOut = mOut0 := by
    rcases hBlk2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmH0⟩
    obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hmH0; exact ⟨m1, m2, hu, hd, h2⟩
  subst hEqO0
  have hdOSl : mOut.inter mSlSt = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlSt
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mSlSt.inter mRemSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSl] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none fun h => hkH (by
        rw [← huHO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h)
    · rw [ite_eq_right hk]
  have hdHSl : mH.inter mSlSt = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlSt
    · rw [ite_eq_left hk]
      exact ExtHashMap.getElem?_eq_none fun h => by
        have h0 : k ∈ mSlSt.inter mRemSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSl] at h0; exact ExtHashMap.not_mem_empty h0
    · rw [ite_eq_right hk]
  let mH2 : Mem 64 := mH.union mSlSt
  have hBlk2' := gfa_mvBlk_out_add_slack hdHSl hBlk2
  have hm2Pack : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ ed.mem (H2, ext1) envRaw ⋆
      td0.mem (H2, ext1) stRaw rt 0#64 envRaw ⋆ Eq mH2) m2 := by
    have hEqH2 : (Eq mH ⋆ Eq mSlSt) = Eq mH2 := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
      · intro h; exact sep_iff.mpr ⟨mH, mSlSt, h, hdHSl, rfl, rfl⟩
    have h0 := sep_iff.mpr ⟨mSlSt, mRemSl, huSl, hdSl, rfl, hmRemSl⟩
    have h1 : ((Eq mH ⋆ Eq mSlSt) ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
        ed.mem (H2, ext1) envRaw ⋆ td0.mem (H2, ext1) stRaw rt 0#64 envRaw)) m2 := by fperm h0
    rw [hEqH2] at h1; fperm h1
  have hSp2 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td0 (Eq mH2) := by
    intro q c hq
    rcases hSp1 q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ he => he ▸ by
        dsimp only [mH2]; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hH))))
  have hAfterLoop := fun (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64)
      (hSnd : rc = 0#32 → PostS ds) =>
    gfa_decls_after_loop (ds := []) (Q := fun _ m' => Q (rc, ()) m') h216 hFitSt hmSlSt hdOSl
      (fun _ H0 ext0' ex0' hBag0 ed0 mH0 mX _ hle0 hEnv0 hInv0 hCl0 hBlk0 hStE0 hEnvK0 hSp0 hmX =>
        let hmX' := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (m := mX)
          (R := LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0' ⋆ ed0.mem (H0, ext0') envRaw ⋆
            Eq mH0) (by omega) (by fperm hmX)
        hFreeSt rc H0 ext0' ex0' hBag0 ed0 mH0 mX hSnd hle0 hEnv0 hInv0 hCl0 hBlk0 hSp0 hStE0
          hEnvK0 (by rw [show 216 + (stCap - 216) = stCap by omega] at hmX'; fperm hmX'))
      rc H' ext' ex' hBag' ed' td' mH' m3
      (fun _ => ⟨VBudget.empty, VBudget.empty, fun _ _ _ _ _ _ => False, {}, Spec.VEnv.empty,
        WFStd3CastB.empty rfl (fun _ _ h => h), trEnvCastB_empty rfl (fun _ _ h => h),
        envFreshAligned_empty, Spec.VEnv.le_refl _,
        fun hF => wfStd3CastB_consistent_bounded (WFStd3CastB.empty rfl (fun _ _ h => h)) hF,
        fun _ h => nomatch h⟩)
  have hEmptyLoopInv : SfDeclLoopInvCastB rt envRaw VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H2 m2 :=
    gfa_twoZoneExt_emptyEnv_to_loopInv hEnvNe hInv2'.1.2.2.2.2.2.1 (by fperm hm2Pack)
  have hMvStale0 : v2MvBlkCacheClearedOrStale envRaw blk rt ed H2 ext1 mH2 := by
    obtain ⟨mvTc0, Rmv0, hSub0, hMvTc0, hmMv0⟩ := hMvZero
    have hleMv0 : LkHeapLeOn (HeapReach H (rcSupp mvTc0.bag)) H H2 :=
      hleH2.anti fun _ => heapReach_mono_roots fun q hq => hSub0 q hq
    have hMvTc2' : sfSafeTcInv (H2, ext1) blk 0#64 mvTc0 := (dl_alignTc_heap_mono hleMv0 hMvTc0).1
    have hmMv2 : (mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆ (Rmv0 ⋆ Eq mSlSt)) mH2 := by
      have h0 := sep_mono (P := mvTc0.mem (H, ext) blk rt 0#64 0#64)
        (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeTcStateData_preserve_on
          (stA := (H, ext)) (stB := (H2, ext1)) hx
          fun q _ tk _ hl => ⟨hKeep1 q tk hl.1, hl.2⟩) hmMv0
      have h1 := sep_iff.mpr ⟨mH, mSlSt, rfl, hdHSl, h0, rfl⟩; fperm h1
    exact ⟨0#64, mvTc0, _, hMvTc2', hmMv2, Or.inl hEnvNe.symm⟩
  refine ⟨dPtrs, hLenP, hFitD, ?_⟩
  exact fl_phase1_loop_run api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hSafeAt hDeclsPM
    hDeclsConj hPresΓ0 hPresΨad hPreDeclsWf hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP hPresPlain
    hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps
    (fun dP d budSub bud lkenv env H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i =>
      hDeclSoundP1 stRaw dP d budSub bud lkenv env H_i H_s ext_i
        (fun q => if q ∈ mOut then ext0 q else none) ex_i hBag_i ed_i td_i (mOut.union mSlSt)
        mH_i m_i)
    (fun dP d budSub bud oc lkenv env H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i =>
      hDeclSoundP2 stRaw dP d budSub bud oc lkenv env H_i H_s ext_i
        (fun q => if q ∈ mOut then ext0 q else none) ex_i hBag_i ed_i td_i (mOut.union mSlSt)
        mH_i m_i)
    hPostP1 hSwitch hrtNe hLenP hLenD hFitD hdOSl hArrOut hDecls hDeclsInRest
    hAfterLoop 0 dPtrs (by simp) (Nat.zero_le _) hStrAll H2 H2 ext1 ex hBag ed td0 mH2 m2
    VBudget.empty VBudget.empty {} Spec.VEnv.empty
    hleR2 hEnv2 hTc2 hInv2' (lkMpzAllocClosedOn_mono hleR2 hClR) hBlk2' hSp2
    (AllocMap.insert_self _ _ _) (fun c hc => hKeep1 envRaw c hc) hdisj2 hEmptyLoopInv
    v2All5Tc4FuseMetaInv_empty sfBudAll3ArityOk_empty sfBudAll3DefEqOk_empty sfQuotUvarsOk_empty
    v2TcEnvNoKernelHookShadow_empty v2TcLkEnvNonIndBound8_empty ⟨rfl, rfl, rfl⟩ (Nat.zero_le _)
    (Or.inl (v2ModeVTcCacheEmpty_init nm _)) hMvStale0 (fun _ h => by simp at h) hm2Pack

private theorem fl_checkFileFromEmptyMv_sound
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mTbl mOut : Mem 64}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest hBag : Bag}
    {mH m : Mem 64} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP1 : ∀ (envRaw stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap)
        (ext_i ext_out : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (mOut_i mH_i m_i : Mem 64),
      tcBound8NonIndDecl d = true → (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
      v2All5Tc4FuseMetaInv bud env →
      SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
      v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
        lkenv.quotInit = false) →
      v2TdClearedOrStale envRaw ed_i td_i →
      v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
            (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
            v2All5Tc4FuseMetaInv bud' env' ∧
            SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
            v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
            (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
              lkenv'.quotInit = false) ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
            (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
              (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
            (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
            (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
              (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
              LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
              (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
              (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
                mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
        (fun _ _ _ _ => False))
    (hDeclSoundP2 : ∀ (envRaw stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i ext_out : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mOut_i mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hStrAll : v2All5Tc4FuseStream ds = true)
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hSwitch : (∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
      (SfStreamSoundDeclContainsCastB8 ds → PostS ds))
    (hrtNe : rt ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hInv : v2HeapInv H (bagAdd hBag rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd hBag rest)))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH)
    (hMvZero : ∃ mvTc Rmv, (∀ q, 0 < mvTc.bag q → 0 < hBag q) ∧
      v2AlignTcInv (H, ext) blk 0#64 mvTc ∧ (mvTc.mem (H, ext) blk rt 0#64 0#64 ⋆ Rmv) mH)
    (hSp : ∀ q c, ext q = some c → q ∈ mH)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (mH' m' : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd hBag' rest)) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH') m' → Q (rc, ()) m') :
    lkSfCheckFileFromEmptySpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem sfEnvInitSpec) lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
        (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
        (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0))
      (rt, 0#64, declsPtr, nDecls, blk + 400#64, ()) m Q (fun _ _ _ _ => False) := by
  have hClR : LkMpzAllocClosedOn H (rcSupp rest) :=
    gfa_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hClAll
  dsimp only [lkSfCheckFileFromEmptySpec]; rw [ite_eq_right hrtNe]
  refine ⟨hdisj, lkTwoZoneExt_malloc_buf (by fperm hm) fun envRaw m1 hres hdisj1 => ?_⟩
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨envCap, hEnvNe, _, h64, _, _, _, hFitE, hEnvNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty hBag mH m1 (fun h => by cases h) (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) hClR hBlk hSp (by fperm hm1)
  dsimp only; rw [ite_eq_right hEnvNe]; rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at h64
  let ext1 := ext.insert envRaw envCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ envRaw := fun he => by rw [he, hEnvNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := envRaw) (n1 := 64) (n2 := envCap - 64) (n := envCap)
    (by omega) (by omega) (by fperm hm1 : (region envRaw envCap ⋆ _) m1)
  obtain ⟨m64, mRem64, hu64, hd64, hm64, hmRem64⟩ := sep_iff.mp (by fperm hm1a :
    (region envRaw 64 ⋆ (region (envRaw + 64#64) (envCap - 64) ⋆ _)) m1)
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hmFull0⟩ := dl_region64_to_envFull hm64
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfV2RoDisjSpec, sfEnvInitSpec]
  refine ⟨hdisj1, es0, c0, l0, t0, q0, tl0, v0, u0, g0, Eq mRem64,
    sep_iff.mpr ⟨m64, mRem64, hu64, hd64, hmFull0, rfl⟩, fun m2 hm2 hdisj2 => ?_⟩
  have hm2Ed : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
      LkDecodeEnvData.empty.mem (H, ext1) envRaw ⋆
      (Eq mH ⋆ region (envRaw + 64#64) (envCap - 64))) m2 := by
    have h1 := sep_mono (fun _ h => LkDecodeEnvData.empty_mem (H, ext1) h) hm2
    have h2 := sep_mono_r (fun _ h => h ▸ hmRem64) h1; fperm h2
  obtain ⟨mSlE, mRemSlE, huSlE, hdSlE, hmSlE, hmRemSlE⟩ := sep_iff.mp (by fperm hm2Ed :
    (region (envRaw + 64#64) (envCap - 64) ⋆ _) m2)
  obtain ⟨mH_0, mRemH0, huH0, _, hEqH0, _⟩ := sep_iff.mp (by fperm hmRemSlE : (Eq mH ⋆ _) mRemSlE)
  subst hEqH0
  have hBlk1 := dl_mvBlkMem_mono (LkHeapLeOn.refl _ H) (fun q c _ h => hKeep1 q c h) hBlk
  have ⟨mHCore, mOut0, huHO, _, hEqO0⟩ : ∃ (mHCore mOut0 : Mem 64),
      mHCore.union mOut0 = mH ∧ mHCore.inter mOut0 = ∅ ∧ mOut = mOut0 := by
    rcases hBlk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmH0⟩
    obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hmH0; exact ⟨m1, m2, hu, hd, h2⟩
  subst hEqO0
  have hdHSl : mH.inter mSlE = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlE
    · rw [ite_eq_left hk]
      exact ExtHashMap.getElem?_eq_none fun h => by
        have h0 : k ∈ mSlE.inter mRemSlE := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSlE] at h0; exact ExtHashMap.not_mem_empty h0
    · rw [ite_eq_right hk]
  have hdOSl : mOut.inter mSlE = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlE
    · rw [ite_eq_left hk]
      exact ExtHashMap.getElem?_eq_none fun h => by
        have h0 : k ∈ mH.inter mSlE := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨by rw [← huHO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h, hk⟩
        rw [hdHSl] at h0; exact ExtHashMap.not_mem_empty h0
    · rw [ite_eq_right hk]
  let mOut2 : Mem 64 := mOut.union mSlE
  let mH2 : Mem 64 := mH.union mSlE
  have hBlk2 := gfa_mvBlk_out_add_slack hdHSl hBlk1
  have hm2Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
      LkDecodeEnvData.empty.mem (H, ext1) envRaw ⋆ Eq mH2) m2 := by
    have hEqH2 : (Eq mH ⋆ Eq mSlE) = Eq mH2 := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
      · intro h; exact sep_iff.mpr ⟨mH, mSlE, h, hdHSl, rfl, rfl⟩
    have h0 := sep_iff.mpr ⟨mSlE, mRemSlE, huSlE, hdSlE, rfl, hmRemSlE⟩
    have h1 : ((Eq mH ⋆ Eq mSlE) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
        LkDecodeEnvData.empty.mem (H, ext1) envRaw)) m2 := by fperm h0
    rw [hEqH2] at h1; fperm h1
  have hArrOut2 : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut2 := by
    intro hne; obtain ⟨hd, Ra, hRa⟩ := hArrOut hne
    exact ⟨hd, Ra ⋆ Eq mSlE, by have h := sep_iff.mpr ⟨mOut, mSlE, rfl, hdOSl, hRa, rfl⟩; fperm h⟩
  have hInv2 : v2HeapInv H (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag
      (bagAdd hBag rest))) := by
    rwa [bagAdd_empty_left, show LkDecodeEnvData.empty.bag = bagEmpty from rfl, bagAdd_empty_left]
  have hCl2 : LkMpzAllocClosedOn H (rcSupp (bagAdd bagEmpty
      (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag rest)))) := by
    rwa [bagAdd_empty_left, show LkDecodeEnvData.empty.bag = bagEmpty from rfl, bagAdd_empty_left]
  have hSp2 : ∀ q c, ext1 q = some c → q = envRaw ∨ q ∈ mH2 := fun q c hq => by
    by_cases hqe : q = envRaw; · exact Or.inl hqe
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqe] at hq
    exact Or.inr (by dsimp only [mH2]; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                     exact Or.inl (hSp q c hq))
  have hMvZero2 : ∃ mvTc Rmv, (∀ q, 0 < mvTc.bag q → 0 < hBag q) ∧
      v2AlignTcInv (H, ext1) blk 0#64 mvTc ∧ (mvTc.mem (H, ext1) blk rt 0#64 0#64 ⋆ Rmv) mH2 := by
    obtain ⟨mvTc0, Rmv0, hSub0, hMvTc0, hmMv0⟩ := hMvZero
    have h0 := sep_mono (P := mvTc0.mem (H, ext) blk rt 0#64 0#64)
      (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeTcStateData_preserve_on
        (stA := (H, ext)) (stB := (H, ext1)) hx
        fun q _ tk _ hl => ⟨hKeep1 q tk hl.1, hl.2⟩) hmMv0
    have h1 := sep_iff.mpr ⟨mH, mSlE, rfl, hdHSl, h0, rfl⟩
    exact ⟨mvTc0, Rmv0 ⋆ Eq mSlE, hSub0, hMvTc0, by fperm h1⟩
  refine fl_checkDeclsHooks_sound api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb hL1
    hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl
    hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps (hDeclSoundP1 envRaw)
    (hDeclSoundP2 envRaw) hStrAll hPostP1 hSwitch hrtNe hEnvNe hdisj2 hLenP hLenD hFitD hArrOut2
    hDecls hDeclsInRest hInv2 hCl2 hBlk2 hMvZero2 hSp2 hm2Pack
    fun rc H3 ext3 ex3 hBag3 ed3 mH3 m3 hSnd3 hle3 _ hInv3 hCl3 hBlk3 hSp3 hEnvK3 hm3 => ?_
  let ext3d : AllocMap := if ed3.es = 0#64 then ext3 else ext3.erase ed3.es
  have hFrED : LkExtFramed ext3d (region envRaw 64 ⋆ Eq mH3) := by
    intro q c hq mx hmx
    have hOld : ext3 q = some c ∧ (ed3.es ≠ 0#64 → q ≠ ed3.es) := by
      dsimp only [ext3d] at hq
      by_cases hes : ed3.es = 0#64
      · rw [ite_eq_left hes] at hq; exact ⟨hq, fun h => absurd hes h⟩
      · rw [ite_eq_right hes] at hq
        have hne : q ≠ ed3.es := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hne] at hq; exact ⟨hq, fun _ => hne⟩
    rcases hSp3 q c hOld.1 with rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact absurd rfl (hOld.2 hne)
    · exact sep_mem_of_left (by fperm hmx : (Eq mH3 ⋆ _) mx) fun _ he => he ▸ hH
  have hInvED : v2HeapInv H3 (bagAdd ed3.bag (bagAdd ex3 (bagAdd hBag3 rest))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv3
  refine lkTwoZoneExt_envDestroy hFrED hInvED (by fperm hm3) fun H4 m4 hle4 hInv4 hm4 => ?_
  have hleR4 : LkHeapLeOn (HeapReach H3 (rcSupp rest)) H3 H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH4 : LkHeapLeOn (HeapReach H3 (rcSupp hBag3)) H3 H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hEsNotH : ed3.es ≠ 0#64 → ed3.es ∉ mH3 := fun hne hIn => by
    obtain ⟨mE, mH0, _, hd, hE, hH0⟩ := sep_iff.mp (by fperm hm3 :
      (ed3.mem (H3, ext3) envRaw ⋆ (Eq mH3 ⋆ _)) m3)
    have h0 : ed3.es ∈ mE.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨gfa_env_es_mem hne hE, sep_mem_of_left hH0 fun _ he => by subst he; exact hIn⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hKeepED : ∀ q c, q ∈ mH3 → ext3 q = some c → ext3d q = some c := fun q c hq hqc => by
    dsimp only [ext3d]; by_cases hes : ed3.es = 0#64
    · rw [ite_eq_left hes]; exact hqc
    · rw [ite_eq_right hes, AllocMap.erase_ne ext3 (fun he => by subst he; exact hEsNotH hes hq)]
      exact hqc
  have hBlk4 := dl_mvBlkMem_mono hleH4 hKeepED hBlk3
  obtain ⟨mH4, hmH4Sp, hBlk4'⟩ := gfa_mvBlk_out_drop_slack hdOSl hBlk4
  have hm4Reg : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d ⋆ region envRaw envCap ⋆
      Eq mH4) m4 := by
    have h1 := sep_mono (P := Eq mH3)
      (fun _ he => by
        subst he; exact sep_mono_r (fun _ (h : mSlE = _) => by subst h; exact hmSlE) hmH4Sp)
      (by fperm hm4)
    have h2 := dl_reg_join (a := envRaw) (n1 := 64) (n2 := envCap - 64) (by omega) (by fperm h1)
    rw [show 64 + (envCap - 64) = envCap by omega] at h2; fperm h2
  have hEnvE4 : ext3d envRaw = some envCap := by
    have hEnv3E : ext3 envRaw = some envCap := hEnvK3 envCap (AllocMap.insert_self _ _ _)
    dsimp only [ext3d]; by_cases hes : ed3.es = 0#64
    · rw [ite_eq_left hes]; exact hEnv3E
    · rw [ite_eq_right hes]
      have hne : envRaw ≠ ed3.es := fun he => by
        obtain ⟨mE, _, _, _, hE, _⟩ :=
          sep_iff.mp (by fperm hm3 : (ed3.mem (H3, ext3) envRaw ⋆ _) m3)
        unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
        cases ht : ed3.tokEs with
        | none => rw [ht] at hE; exact False.elim hE
        | some cap =>
          rw [ht] at hE; obtain ⟨hsl, hraw, hsp⟩ := hE
          obtain ⟨mFull, mSlots, _, hd0, hFull, hSlots⟩ := sep_iff.mp (by fperm hsp :
            (lkEnvFullMem envRaw ed3.es ed3.cap ed3.len ed3.tombs ed3.qi ed3.tl ed3.ver 0#64
              ed3.upGen ⋆ (lkEnvSlots ed3.es ed3.slots ⋆
                lkDecodeModel.rawSlack ed3.es (ed3.cap.toNat * 32) cap)) mE)
          have h1 : envRaw ∈ mFull := by
            unfold lkEnvFullMem lkEnvStructMem at hFull
            exact sep_mem_of_left (by fperm hFull : (cell64 envRaw ed3.es ⋆ _) mFull)
              fun _ hc => dl_cell64_base hc
          have h2 : ed3.es ∈ mSlots := by
            cases hs : ed3.slots with
            | nil =>
              have hc0 : ed3.cap.toNat = 0 := by rw [← hsl, hs]; rfl
              rw [hs, hc0] at hSlots; simp only [lkEnvSlots, Nat.zero_mul] at hSlots
              dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hSlots
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hSlots
              exact region_mem_base (by have := hraw.2.2.2.1; omega) hSlots
            | cons s _ =>
              rw [hs] at hSlots; unfold lkEnvSlots LkEnvSlot.atPtr at hSlots
              exact sep_mem_of_left (by fperm hSlots : (cell64 ed3.es s.name ⋆ _) _)
                fun _ hc => dl_cell64_base hc
          have h0 : envRaw ∈ mFull.inter mSlots := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, he ▸ h2⟩
          rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
      rw [AllocMap.erase_ne _ hne]; exact hEnv3E
  have hSp4 : ∀ q c, ext3d q = some c → q = envRaw ∨ q ∈ mH4 := by
    intro q c hq
    have hOld : ext3 q = some c ∧ (ed3.es ≠ 0#64 → q ≠ ed3.es) := by
      dsimp only [ext3d] at hq
      by_cases hes : ed3.es = 0#64
      · rw [ite_eq_left hes] at hq; exact ⟨hq, fun h => absurd hes h⟩
      · rw [ite_eq_right hes] at hq
        have hne : q ≠ ed3.es := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hne] at hq; exact ⟨hq, fun _ => hne⟩
    rcases hSp3 q c hOld.1 with rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inl rfl
    · exact absurd rfl (hOld.2 hne)
    · obtain ⟨mA, mB, hu, _, hA, hB⟩ := sep_iff.mp hmH4Sp; subst hA; subst hB
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hH
      rcases hH with hqH | hqSl
      · exact Or.inr hqH
      · left
        obtain ⟨mE, _, _, _, hER, _⟩ := sep_iff.mp (by fperm hm4Reg : (region envRaw envCap ⋆ _) m4)
        have hqE : q ∈ mE := by
          have h0 := dl_region_split (p := envRaw) (n1 := 64) (n2 := envCap - 64) (n := envCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hER)
          rw [sep_emp] at h0; obtain ⟨_, mSl', hu', _, _, hSl'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (UnivAddDeclIndWpBase.region_mem_iff hSl' q).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff hmSlE q).mp hqSl)
        exact (dl_live_in_region_eq (by fperm hm4Reg :
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d ⋆ (region envRaw envCap ⋆ Eq mH4)) m4)
          hEnvE4 hq ⟨mE, hER, hqE⟩).1
  have hFrFreeE : LkExtFramed (ext3d.erase envRaw) (Eq mH4) := by
    intro q c hq mx hmx; subst hmx
    have hne : q ≠ envRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    rw [AllocMap.erase_ne _ hne] at hq; exact (hSp4 q c hq).resolve_left hne
  have hEnvNotH4 : envRaw ∉ mH4 := fun hIn => by
    obtain ⟨mR, mH0, _, hd, hR, hH0⟩ := sep_iff.mp (by fperm hm4Reg :
      (region envRaw envCap ⋆ (Eq mH4 ⋆ LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d)) m4)
    have h0 : envRaw ∈ mR.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hH0 fun _ he => by subst he; exact hIn⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  refine lkTwoZoneExt_free_buf hEnvNe (by omega) hEnvE4 hFrFreeE hm4Reg fun m5 hm5 => ?_
  exact hQ rc H4 (ext3d.erase envRaw) ex3 hBag3 mH4 m5 hSnd3 (lkHeapLeOn_reach_trans hle3 hleR4)
    hInv4 (lkMpzAllocClosedOn_mono hleR4 hCl3)
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H4) (fun q c hq hqc => by
      rw [AllocMap.erase_ne ext3d (fun he => by subst he; exact hEnvNotH4 hq)]; exact hqc) hBlk4')
    (fun q c hq => by
      have hne : q ≠ envRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq; exact (hSp4 q c hq).resolve_left hne) (by fperm hm5)

private theorem fl_jit_finish {rt blk mvPtr rsl ev csH pins np outHits oldHits mvEnv5 : BitVec 64}
    {pad2 : BitVec 32} {blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {H H2 H5 : LkHeapMap} {ext ext5 : AllocMap} {rest ex5 : Bag} {ds : List LkDecl}
    {mvTc5 : LkDecodeTcStateData} {mOutBase mOut : Mem 64} {PostS : List LkDecl → Prop}
    {Q : Post [i32]}
    (h632 : 632 ≤ blkCap) (hFitB : blk.toNat + blkCap < 2 ^ 64)
    (hNp1 : 1 ≤ np.toNat) (hPesL : pes.length = np.toNat)
    (hPinE : ext pins = some pinCap)
    (hBlkE5 : ext5 blk = some blkCap) (hPinE5 : ext5 pins = some pinCap)
    (hOutE5 : ∀ q c, q ∈ mOut → (if q ∈ mOutBase then ext q else none) = some c → ext5 q = some c)
    (hMvTc5 : v2AlignTcInv (H5, ext5) blk mvEnv5 mvTc5)
    (hPart5 : ∀ q c, ext5 q = some c →
      q = blk ∨ q = pins ∨ v2TcCacheBufs mvTc5 q = some c ∨ q ∈ mOut)
    (hmOut : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) mOut)
    (hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2)
    (hle25 : LkHeapLeOn (HeapReach H2 (rcSupp rest)) H2 H5)
    (hInv5 : v2HeapInv H5 (bagAdd ex5 (bagAdd (bagAdd mvTc5.bag
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) rest)))
    (hFreeBlk : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX) :
    ∀ {pCb jitExecFn nbTbl hits5 misses5 rej5 t2' t3' t4' t5' t6'
        u8' u9' u10' u11' u12' nb0' nb1' nb2' nb3' nb4' nb5' nb6' nbMrd' nbFl' nbRsv' : BitVec 64}
      {t0' t1' rc : BitVec 32} (hitsOut : BitVec 64) (m6 : Mem 64),
      (rc = 0#32 → PostS ds) →
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
       mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits5 misses5 rej5 ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       array64 (blk + 624#64) [csH] ⋆
       region (blk + 632#64) (blkCap - 632) ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) m6 →
      lkCps lkTcStateDestroyExtSpec (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rc hitsOut m6 hSnd hm6
  have hm6Mid := gfa_mvBlkMid_to_region416 (by fperm hm6)
  obtain ⟨hExtEqD, hDisjD⟩ := gfa_split_tcBufs (by fperm hm6Mid)
  let extRest := fun q => if (v2TcCacheBufs mvTc5 q).isSome then none else ext5 q
  have hRestSp : ∀ q c, extRest q = some c → q = blk ∨ q = pins ∨ q ∈ mOut := by
    intro q c hq; dsimp only [extRest] at hq
    cases hb : v2TcCacheBufs mvTc5 q with
    | some _ => rw [hb] at hq; simp at hq
    | none =>
      rw [hb] at hq; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      rcases hPart5 q c hq with rfl | rfl | hM | hO
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hb] at hM; cases hM
      · exact Or.inr (Or.inr hO)
  have hFrD : LkExtFramed extRest (region blk 216 ⋆
      (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase)) := by
    intro q c hq mx hmx
    rcases hRestSp q c hq with rfl | rfl | hO
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
        fun _ hp => dl_pins_base (by omega) hp
    · exact sep_mem_of_left (by fperm hmx :
        ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) ⋆ _) mx)
        fun _ hx => gfa_out_same_dom hmOut hx hO
  have hInvD : v2HeapInv H5 (bagAdd mvTc5.bag (bagAdd ex5
      (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv5
  refine lkTwoZoneExt_tcStateDestroy hExtEqD hDisjD hFrD hInvD (by fperm hm6Mid)
    fun H7 m7 hle57 hInv7 hm7 => ?_
  have hleR57 : LkHeapLeOn (HeapReach H5 (rcSupp rest)) H5 H7 :=
    hle57.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hm7Reg : (LkTwoZoneExtInv rt H7 LkPersistMap.empty extRest ⋆ region blk blkCap ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) m7 := by
    have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm7)
    have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
    rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
  have hBlkNotBuf : v2TcCacheBufs mvTc5 blk = none := gfa_tc_base_not_buf hMvTc5 (by fperm hm6)
  exact hFreeBlk rc H7 extRest ex5 hitsOut m7 hSnd
    (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hleR2 hle25) hleR57) hInv7
    (by dsimp only [extRest]; rw [hBlkNotBuf]; exact hBlkE5)
    (fun q c hq h0 => by
      dsimp only [extRest]
      rcases hq with rfl | hO
      · have hN := gfa_tc_not_buf_of (m3 := m6) hMvTc5
          (P := univPinArrayMem q pes ⋆ _) (by fperm hm6)
          (fun _ h => sep_mem_of_left h fun _ hp => dl_pins_base (by omega) hp)
        rw [hN]; rw [hPinE] at h0; cases h0; exact hPinE5
      · have hN := gfa_tc_not_buf_of (m3 := m6) hMvTc5
          (P := Eq mOutBase ⋆ _) (by fperm hm6)
          (fun _ h => sep_mem_of_left h fun _ he => he ▸ hO)
        rw [hN]
        exact hOutE5 q c (by
          obtain ⟨_, mB, huB, _, _, hBm⟩ := sep_iff.mp hmOut; subst hBm
          rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO)
          (by simp [hO, h0]))
    (fun q c hq mx hmx => by
      have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      rcases hRestSp q c hq with rfl | rfl | hO
      · exact absurd rfl hne
      · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
          fun _ hp => dl_pins_base (by omega) hp
      · exact sep_mem_of_left (by fperm hmx :
          ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
            (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) ⋆ _) mx)
          fun _ hx => gfa_out_same_dom hmOut hx hO) hm7Reg

private theorem fl_jit_free_blk {rt blk mvPtr outHits rsl ev csH pins np : BitVec 64}
    {pad2 : BitVec 32} {blkCap pinCap : Nat} {pes : List PinEntryTuple} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {mOutBase : Mem 64}
    {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hBlkNe : blk ≠ 0#64) (h632 : 632 ≤ blkCap) (hNp1 : 1 ≤ np.toNat)
    (hPesL : pes.length = np.toNat)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (hitsOut : BitVec 64) (m' : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed ext'
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) m' → Q (rc, ()) m') :
    ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
  intro rc H' ext' ex' hitsOut mX hSnd hle' hInv' hBlkE' hKeep' hFrF hmX
  have hBlkNotPO : blk ≠ pins ∧ blk ∉ mOutBase := by
    refine ⟨fun he => ?_, fun hIn => ?_⟩
    · subst he; obtain ⟨mR, mP, _, hd, hR, hP⟩ := sep_iff.mp (by fperm hmX :
        (region blk blkCap ⋆ (univPinArrayMem blk pes ⋆ _)) mX)
      have h0 : blk ∈ mR.inter mP := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hP fun _ hp =>
          dl_pins_base (by omega) hp⟩
      rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
    · obtain ⟨mR, mO, _, hd, hR, hO⟩ := sep_iff.mp (by fperm hmX :
        (region blk blkCap ⋆ (Eq mOutBase ⋆ _)) mX)
      have h0 : blk ∈ mR.inter mO := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hO fun _ he => he ▸ hIn⟩
      rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  refine lkTwoZoneExt_free_buf hBlkNe (by omega) hBlkE' hFrF (by fperm hmX) fun mEnd hmEnd => ?_
  exact hQ rc H' (ext'.erase blk) ex' hitsOut mEnd hSnd hle' hInv'
    (fun q c hq h0 => by
      have hne : q ≠ blk := hq.elim (fun h => h ▸ hBlkNotPO.1.symm) (fun h he =>
        hBlkNotPO.2 (he ▸ h))
      rw [AllocMap.erase_ne _ hne]; exact hKeep' q c hq h0) hFrF (by fperm hmEnd)

private theorem fl_jit_write_hits_and_finish
    {rt blk mvPtr outHits pCb jitExecFn nbTbl rsl ev csH pins np oldHits : BitVec 64}
    {pad2 rc : BitVec 32} {blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {ds : List LkDecl} {PostS : List LkDecl → Prop}
    {H H2 H5 : LkHeapMap} {ext ext5 : AllocMap} {ex5 rest : Bag}
    {mOut mOutBase m5 : Mem 64} {Q : Post [i32]}
    {mvEnv5 hits5 misses5 rej5 t2' t3' t4' t5' t6' u8' u9' u10' u11' u12'
      nb0' nb1' nb2' nb3' nb4' nb5' nb6' nbMrd' nbFl' nbRsv' : BitVec 64}
    {t0' t1' : BitVec 32} {mvTc5 : LkDecodeTcStateData}
    (h632 : 632 ≤ blkCap) (hFitB : blk.toNat + blkCap < 2 ^ 64)
    (hNp1 : 1 ≤ np.toNat) (hPesL : pes.length = np.toNat)
    (hPinE : ext pins = some pinCap)
    (hBlkE5 : ext5 blk = some blkCap) (hPinE5 : ext5 pins = some pinCap)
    (hOutE5 : ∀ q c, q ∈ mOut → (if q ∈ mOutBase then ext q else none) = some c →
      ext5 q = some c)
    (hMvTc5 : v2AlignTcInv (H5, ext5) blk mvEnv5 mvTc5)
    (hSp5' : ∀ q c, ext5 q = some c → q = blk ∨ q = pins ∨ v2TcCacheBufs mvTc5 q = some c ∨
      q ∈ mOut)
    (hmOut : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) mOut)
    (hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2)
    (hle25 : LkHeapLeOn (HeapReach H2 (rcSupp rest)) H2 H5)
    (hInv5 : v2HeapInv H5 (bagAdd ex5 (bagAdd (bagAdd mvTc5.bag
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) rest)))
    (hFreeBlk : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64), (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX)
    (hSnd5 : rc = 0#32 → PostS ds)
    (hm5Unp : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits5 misses5 rej5 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m5) :
    (if outHits = 0#64 then
       lkCps lkTcStateDestroyExtSpec (blk, ())
         (fun () m7 => lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m5
     else
       ∃ hits oldH Rw,
         (cell64 (blk + 424#64) hits ⋆ cell64 outHits oldH ⋆ Rw) m5 ∧
         ∀ m6, (cell64 (blk + 424#64) hits ⋆ cell64 outHits hits ⋆ Rw) m6 →
           lkCps lkTcStateDestroyExtSpec (blk, ())
             (fun () m7 => lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6)
      := by
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh]
    exact fl_jit_finish (mOutBase := mOutBase) h632 hFitB hNp1 hPesL hPinE hBlkE5 hPinE5
      hOutE5 hMvTc5 hSp5' hmOut hleR2 hle25 hInv5 hFreeBlk oldHits m5 hSnd5 hm5Unp
  · rw [ite_eq_right hoh]; rw [ite_eq_right hoh] at hm5Unp
    refine ⟨hits5, oldHits,
      LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆ mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
      cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 400#64 + 8#64) (blk + 608#64) ⋆
      cell (t := i32) (blk + 400#64 + 16#64) 0#32 ⋆ cell (t := i32) (blk + 400#64 + 20#64) 1#32 ⋆
      cell64 (blk + 400#64 + 32#64) misses5 ⋆ cell64 (blk + 400#64 + 40#64) rej5 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆ Eq mOutBase,
      by unfold lkAccelHooksMem at hm5Unp
         rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega] at hm5Unp; fperm hm5Unp,
      fun m6 hm6 => fl_jit_finish (mOutBase := mOutBase) h632 hFitB hNp1 hPesL hPinE hBlkE5 hPinE5
        hOutE5 hMvTc5 hSp5' hmOut hleR2 hle25 hInv5 hFreeBlk hits5 m6 hSnd5 (by
          rw [ite_eq_right hoh]; unfold lkAccelHooksMem
          rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega]; fperm hm6)⟩

public section

/-- **Unified 2-Phase Aligned Mode-V + Kissat Loop (`v2All5Tc4Fuse_checkFileModeVWithJit_sound`):**
handles BOTH pure non-inductive bound-8 streams (yielding `SfStreamSoundFullCicCastB8 ds`) AND
mixed all-5 `v2All5Tc4FuseStream ds = true` streams (running Phase 1 on `nonIndPrefix` via
`hDeclSoundP1` and switching seamlessly to Phase 2 on the first `.inductDecl` via `hDeclSoundP2`,
yielding `SfStreamSoundDeclContainsCastB8 ds`)! -/
theorem v2All5Tc4Fuse_checkFileModeVWithJit_sound
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt declsPtr nDecls mvPtr jitExecFn outHits oldHits pCb nbTbl cntPtr pins np rsl ev csH :
      BitVec 64}
    {pad2 : BitVec 32} {pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {mTbl mOutBase m : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntVal : loadVal (roLoadMem ro.mem m) i64 cntPtr = some 1#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP1 : ∀ (blk envRaw stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap)
        (ext_i ext_out : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (blkCap : Nat) (mOut_i mH_i m_i : Mem 64),
      tcBound8NonIndDecl d = true → (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb jitExecFn nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
        mOut_i (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
      v2All5Tc4FuseMetaInv bud env →
      SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
      v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
        lkenv.quotInit = false) →
      v2TdClearedOrStale envRaw ed_i td_i →
      v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
            (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
            v2All5Tc4FuseMetaInv bud' env' ∧
            SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
            v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
            (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
              lkenv'.quotInit = false) ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
            (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
              (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
            (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
            (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
              (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
              LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
              (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
              (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
                mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
        (fun _ _ _ _ => False))
    (hDeclSoundP2 : ∀ (blk envRaw stRaw dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i ext_out : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (blkCap : Nat) (mOut_i mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb jitExecFn nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
        mOut_i (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hStrAll : v2All5Tc4FuseStream ds = true)
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hSwitch : (∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
      (SfStreamSoundDeclContainsCastB8 ds → PostS ds))
    (hrtNe : rt ≠ 0#64) (hMvNe : mvPtr ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hPinsNe : pins ≠ 0#64) (hNp1 : 1 ≤ np.toNat) (hNpLe : np.toNat ≤ 256)
    (hPesL : pes.length = np.toNat) (hPin32 : np.toNat * 32 ≤ pinCap)
    (hFitP : pins.toNat + pinCap < 2 ^ 64) (hPinE : ext pins = some pinCap)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOutBase)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM)
    (hCsD : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE))
    (hInv : v2HeapInv H (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)))
    (hSp : ∀ q c, ext q = some c → q = pins ∨ q ∈ mOutBase)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (hitsOut : BitVec 64) (m' : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed ext'
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) m' → Q (rc, ()) m') :
    lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
      (lkSfV2NativeBinTableCountRoSpec ro) (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
      c0MheapFreeSpec (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
      (lkSfV2RoDisjSpec ro.mem lkCpp0AccelHooksInitSpec)
      (lkSfCheckFileFromEmptySpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
        (lkSfV2RoDisjSpec ro.mem sfEnvInitSpec) lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
          (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
          (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)))
      (rt, declsPtr, nDecls, mvPtr, jitExecFn, outHits, ()) m Q (fun _ _ _ _ => False) := by
  let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  dsimp only [lkSfV2CheckFileModeVWithJitSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hMvNe⟩)]
  refine ⟨1#32, _, by unfold lkSfModeVSpecMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  dsimp only [lkCps, lkSfV2NativeBinTablePtrRoSpec, lkSfV2NativeBinTableCountRoSpec,
    lkSfV2RoDisjSpec]
  refine ⟨nbTbl, hTblAddr, cntPtr, 1#64, hCntAddr, hCntVal, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((1024#64 : BitVec 64).ult 1#64 = true))]
  refine ⟨hdisj, lkTwoZoneExt_malloc_buf (by fperm hm) fun blk m1 hres hdisj1 => ?_⟩
  rcases hres with ⟨rfl, hm1⟩ | ⟨blkCap, hBlkNe, _, h632, _, _, _, hFitB, hBlkNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty oldHits m1 (fun h => by cases h) (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) (fun _ _ _ h => h)
      (fun q c hq mx hmx => by
        rcases hSp q c hq with rfl | hO
        · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
            fun _ hp => dl_pins_base (by omega) hp
        · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
      (by fperm hm1)
  dsimp only; rw [ite_eq_right hBlkNe]
  rw [show (624#64 + 1#64 * 8#64 : BitVec 64).toNat = 632 from rfl] at h632
  let ext1 := ext.insert blk blkCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ blk := fun he => by rw [he, hBlkNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := blk) (n1 := 216) (n2 := blkCap - 216) (n := blkCap)
    (by omega) (by omega) (by fperm hm1 : (region blk blkCap ⋆ _) m1)
  have hm1b := dl_region_split (p := blk + 216#64) (n1 := 416) (n2 := blkCap - 632)
    (n := blkCap - 216) (by omega) (by omega)
    (by fperm hm1a : (region (blk + 216#64) (blkCap - 216) ⋆ _) m1)
  rw [show blk + 216#64 + BitVec.ofNat 64 416 = blk + 632#64 by bv_omega] at hm1b
  have hFr1 : LkExtFramed ext1 (region blk 216 ⋆
      (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase)) := by
    intro q c hq mx hmx
    by_cases hqb : q = blk
    · subst hqb; exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
        fun _ hp => dl_pins_base (by omega) hp
    · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO
  have hFreeBlk := fl_jit_free_blk (pinCap := pinCap) hBlkNe h632 hNp1 hPesL hQ
  refine ⟨hdisj1, lkTwoZoneExt_tcStateInit hBlkNe (Or.inl ⟨rfl, rfl⟩) hFr1 hInv hClAll
    (by fperm hm1b)
    (fun H' m2 hle' hInv' _ hm2 _ => by
      dsimp only; rw [ite_eq_left rfl]
      have hm2Reg : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region blk blkCap ⋆
          lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
          (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m2 := by
        have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm2)
        have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
        rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
      exact hFreeBlk 15#32 H' ext1 bagEmpty oldHits m2 (fun h => by cases h)
        (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (by rwa [bagAdd_empty_left]) (AllocMap.insert_self _ _ _)
        (fun q c _ h0 => hKeep1 q c h0)
        (fun q c hq mx hmx => by
          have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
          rw [AllocMap.erase_ne _ hne] at hq
          dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hne] at hq
          rcases hSp q c hq with rfl | hO
          · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
              fun _ hp => dl_pins_base (by omega) hp
          · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
        hm2Reg)
    fun nm H2 m2 _ hle2 _ hMvTc2 hInv2 hCl2 hm2 hdisj2 => ?_⟩
  let mvTc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag 0#64 0#64)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨mR2, mRem2, huR2, hdR2, hmR2, hmRem2⟩ := sep_iff.mp (by fperm hm2 :
    ((LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
      region (blk + 632#64) (blkCap - 632) ⋆ univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) ⋆
     (region (blk + 216#64) 416 ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2)) m2)
  have hm2Eq : (region (blk + 216#64) 416 ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆ Eq mR2) m2 := by
    have h0 := sep_iff.mpr ⟨mR2, mRem2, huR2, hdR2, rfl, hmRem2⟩; fperm h0
  obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, sh0, hm2Mid⟩ := gfa_region416_to_mvBlkMid (by fperm hm2Eq)
  refine ⟨rsl, ev, 0#64, 0#64, 0#64, csH, pins, np, 1#32, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, [sh0], region (blk + 400#64) 48 ⋆ Eq mR2,
    hCbAddr, rfl, by fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem,
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem] hm2Mid, fun m3 hm3 => ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#64 : BitVec 64) = 0#64),
    show List.replicate (1#64 : BitVec 64).toNat csH = [csH] from rfl] at hm3
  have hdisj3 : m3.inter ro.mem = ∅ := gfa_mvBlk_init_roDisj hdisj2 hm2Eq
    (by fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem,
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem] hm3)
  have hm3Full := sep_mono (P := Eq mR2) (fun _ he => he ▸ hmR2) (by fperm hm3)
  dsimp only [lkSfV2RoDisjSpec, lkCpp0AccelHooksInitSpec]
  refine ⟨hdisj3, _, (by fperm hm3Full : (region (blk + 400#64) 48 ⋆ _) m3),
    fun m4 hm4 hdisj4 => ?_⟩
  obtain ⟨mOut, mRemO, huO, hdO, hmOut, hmRemO⟩ := sep_iff.mp (by fperm hm4 :
    ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) ⋆ _) m4)
  have hm4Out : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
      (mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64) 0#64 0#64 0#64 csH
         jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 64#64 128#64 0#64 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆ Eq mOut)) m4 := by
    have h0 := sep_iff.mpr ⟨mOut, mRemO, huO, hdO, rfl, hmRemO⟩
    fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem, UnivV2DriverWpLoop.lkSfV2AccelCtxMem] h0
  obtain ⟨mRemH4, mH4, huH4, hdH4, hmRemH4, hmH4⟩ := sep_iff.mp hm4Out
  have hleMv2 : LkHeapLeOn (HeapReach H (rcSupp mvRoots)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega
  have hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega
  have hDenMono2 : ∀ q v, 0 < mvRoots q → lkDecodeModel.den (H, AllocMap.empty) q v →
      lkDecodeModel.den (H2, AllocMap.empty) q v := fun q v hq hd =>
    lkDecodeDenNz_mono_on hleMv2 (heapClosed_reach H _) (TwoZoneReach.root hq) hd
  let extOut : AllocMap := fun q => if q ∈ mOutBase then ext q else none
  have hOff : ∀ k : Nat, 0 < k → k ≤ 632 → blk + BitVec.ofNat 64 k ≠ 0#64 := fun k hk hle =>
    gfa_blk_add_ne0 k hk (by omega) hFitB
  have hBlk4 : v2MvBlkMem rt blk pCb jitExecFn nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      extOut mOut (H2, ext1) (bagAdd mvTc0.bag mvRoots) mH4 :=
    ⟨hBlkNe, hOff 216 (by decide) (by decide), hOff 248 (by decide) (by decide),
     hOff 296 (by decide) (by decide), hOff 448 (by decide) (by decide),
     hOff 504 (by decide) (by decide), hOff 608 (by decide) (by decide),
     hOff 624 (by decide) (by decide),
     h632, hFitB, AllocMap.insert_self _ _ _, hPinsNe, hNp1, hNpLe, hPesL, hPin32, hFitP,
     hKeep1 pins pinCap hPinE, hTblNe,
     (fun q c _ h0 => by
       dsimp only [extOut] at h0; by_cases hmB : q ∈ mOutBase
       · rw [ite_eq_left hmB] at h0; exact hKeep1 q c h0
       · rw [ite_eq_right hmB] at h0; cases h0),
     gfa_mpzClosed_anti (fun q hq => by dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega) hCl2,
     modeVBlobDen_preserve_of_den hDen hDenMono2 (fun _ hx => hx),
     (fun hne => let ⟨shE, hsh⟩ := hCsD hne
       ⟨shE, hDenMono2 csH (.expr shE) (by
         unfold mvRoots sfModeVRootsBag bagOfOpt bagAdd bagSingle
         simp only [hne, ↓reduceIte]; omega) hsh⟩),
     0#64, mvTc0, 0#64, 0#64, 0#64, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 64#64,
     128#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 64#64, 128#64, 0#64, rfl, hMvTc2,
     hmH4⟩
  have hArrOut4 : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut := by
    intro hne; obtain ⟨hd, Ra, hRa⟩ := hArrOut hne
    exact ⟨hd, _, by
      have h := sep_mono (P := Eq mOutBase) (fun _ he => he ▸ hRa) (by fperm hmOut); fperm h⟩
  have hDecls2 : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H2 (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)) := fun i hi =>
    let ⟨h1, h2⟩ := hDecls i hi
    ⟨h1, liveDeclIn_mono_on hleR2 (heapClosed_reach _ _)
      (TwoZoneReach.root (hDeclsInRest _ (gfa_decls_pos hi h1))) h2⟩
  have hSp4 : ∀ q c, ext1 q = some c → q ∈ mH4 := fun q c hq => by
    by_cases hqb : q = blk
    · subst hqb
      exact sep_mem_of_left (by fperm hmH4 : (mvTc0.mem (H2, ext1) q rt 0#64 0#64 ⋆ _) mH4)
        fun _ hM => dl_tc_mem_base hM
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmH4 : (univPinArrayMem q pes ⋆ _) mH4)
        fun _ hP => dl_pins_base (by omega) hP
    · exact sep_mem_of_left (by fperm hmH4 : (Eq mOut ⋆ _) mH4)
        fun _ he => he ▸ by
          obtain ⟨_, mB, huB, _, _, hBm⟩ := sep_iff.mp hmOut; subst hBm
          rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO
  have hInv4 : v2HeapInv H2 (bagAdd (bagAdd mvTc0.bag mvRoots) rest) :=
    v2HeapInv_weaken (fun q => by dsimp only [mvTc0, mvRoots, bagAdd]; omega) hInv2
  have hCl4 : LkMpzAllocClosedOn H2 (rcSupp (bagAdd (bagAdd mvTc0.bag mvRoots) rest)) :=
    gfa_mpzClosed_anti
      (fun q hq => by dsimp only [mvTc0, mvRoots, rcSupp, bagAdd] at hq ⊢; omega) hCl2
  have hMvZero4 : ∃ mvTc Rmv, (∀ q, 0 < mvTc.bag q → 0 < bagAdd mvTc0.bag mvRoots q) ∧
      v2AlignTcInv (H2, ext1) blk 0#64 mvTc ∧ (mvTc.mem (H2, ext1) blk rt 0#64 0#64 ⋆ Rmv) mH4 :=
    ⟨mvTc0, _, fun q hq => by dsimp only [bagAdd]; omega, hMvTc2, by fperm hmH4⟩
  refine fl_checkFileFromEmptyMv_sound api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb
    hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hΨNb hCkM hDqM
    hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps
    (fun envRaw stRaw dP d budSub bud lkenv env H_i H_s ext_i ext_out ex_i hBag_i ed_i td_i
        mOut_i mH_i m_i =>
      hDeclSoundP1 blk envRaw stRaw dP d budSub bud lkenv env H_i H_s ext_i ext_out ex_i hBag_i
        ed_i td_i blkCap mOut_i mH_i m_i)
    (fun envRaw stRaw dP d budSub bud oc lkenv env H_i H_s ext_i ext_out ex_i hBag_i ed_i td_i
        mOut_i mH_i m_i =>
      hDeclSoundP2 blk envRaw stRaw dP d budSub bud oc lkenv env H_i H_s ext_i ext_out ex_i hBag_i
        ed_i td_i blkCap mOut_i mH_i m_i)
    hStrAll hPostP1 hSwitch hrtNe hdisj4 hLenP hLenD hFitD hArrOut4 hDecls2 hDeclsInRest hInv4
    hCl4 hBlk4 hMvZero4 hSp4
    (by have h := sep_iff.mpr ⟨mRemH4, mH4, huH4, hdH4, hmRemH4, rfl⟩; fperm h)
    fun rc H5 ext5 ex5 hBag5 mH5 m5 hSnd5 hle25 hInv5 _ hBlk5 hSp5 hm5 => ?_
  rcases hBlk5 with ⟨_, _, _, _, _, _, _, _, _, _, hBlkE5, _, _, _, _, _, _, hPinE5, _, hOutE5,
    _, _, _, mvEnv5, mvTc5, hits5, misses5, rej5, t0', t1', t2', t3', t4', t5', t6',
    u8', u9', u10', u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv',
    rfl, hMvTc5, hmH5⟩
  have hPart5 := dl_mvBlk_ext_partition h632 hFitB hBlkE5 hNpLe hPesL hPin32 hFitP hPinE5
    (by fperm hm5) hmH5
  have hm5Unp : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits5 misses5 rej5 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m5 := by
    have h1 := sep_mono (P := Eq mH5) (fun _ he => he ▸ hmH5) (by fperm hm5)
    have h2 := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmOut) (by fperm h1)
    fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem, UnivV2DriverWpLoop.lkSfV2AccelCtxMem] h2
  dsimp only
  exact fl_jit_write_hits_and_finish (mOutBase := mOutBase) h632 hFitB hNp1 hPesL hPinE hBlkE5
    hPinE5 hOutE5 hMvTc5 (fun q c hq => hPart5 q c hq (hSp5 q c hq)) hmOut hleR2 hle25 hInv5
    hFreeBlk hSnd5 hm5Unp

end

#assert_std3 v2All5Tc4Fuse_checkFileModeVWithJit_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseLoop
