/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Semantic Discharge — Shard 3: Arch-Free Top Capstone & `Nat`/`List.{u}` `0`-Hyp Witness
  (`SingleFile/UnivV2IndObsSemCloseTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Minimal Reduced Stage-3 Premise (`v2IndSemS3Reduced`) & Complete Stage-3 Discharge
   (`v2IndSem_stage3Sem_of_reduced`):**
   eliminates ALL `6/6` cache laws (`v2ObsWireS3TdOkProps` via `v2IndSem_s3TdOkProps`), ALL
   `.sort` `lk_v2_ind_tc_ensure_sort` obligations (via `v2IndSem_tcEnsureSort_sort_of_canon`),
   AND ALL `10` pure/meta conjuncts of `v2ObsWireIndStage3Sem` (`hNE`, `hOkV`, `hCoh`, `hNonLit`,
   `hProjNoOcc`, `hCanonHooks`, `hParAl`, `hResB`, `hTyEquiv`, `hF8`, `hDummy`), reducing
   `v2ObsWireIndStage3Sem` strictly to Stage-1 `hChkNg` + Stage-3 `lk_v2_ind_tc_{check,is_def_eq,
   infer}` + non-`.sort` `lk_v2_ind_tc_ensure_sort` on concrete `v2IndSemTdCicOk`!
2. **End-to-End Arch-Free Wiring (`v2IndSem_adAddIndLeaf_of_reduced`,
   `v2IndSem_checkDeclHooks_ind_of_reduced`,
   `v2IndSem_checkSingleFileStd3_all5_tc4Le_reduced_closed`):**
   wires `v2IndSem_stage3Sem_of_reduced` directly into `v2IndObs_adAddIndLeaf_of_wire`,
   `v2IndObs_checkDeclHooks_ind_of_leaf`, and
   `v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed`
   over ALL 5 declaration kinds (`lkSfV2SingleFileStd3NoMDataAll5FusedDom`, LIVE Kissat Mode-V
   `hooks = blk + 400#64 ≠ 0#64`)!
3. **Compile-Time `MetaM`-Verified `0`-Hypothesis Constructive Master Witness
   (`v2IndObsSemClose_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
   conjunct non-trivial):**
   constructively certifies on real compiled `sfV2IndCanonPreEnv`:
   - `6/6` `v2ObsWireS3TdOkProps` on `v2IndSemTdCicOk` for BOTH monomorphic **`Nat : Type`** AND
     polymorphic **`List.{u} : Type u → Type u`**,
   - Real compiled `lk_v2_ind_tc_ensure_sort` (`.sort`), `lk_v2_ind_tc_whnf` (`v2ObsIsPiSort`),
     and `lk_v2_ind_tc_infer` (`.fvar`) on `sfV2IndCanonPreEnv`,
   - Pure Stage-3 meta-discharges on BOTH `Nat` AND polymorphic `List.{u}`
     (`v2IndSem_nonLit_of_bool`, `v2IndSem_ctorParamAlign_of_eqv`, `v2Obs_noStructProj`,
     `v2Obs_canonHooksOk_of_noShadow`), and
   - Concrete mixed all-5 stream `[idProp, idPropThm, Nat]` (`v2All5BothNatLksfBytes`)!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsSemCloseTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (lkTcStateInitExtSpec)
open UnivArenaDriverWpExt (lkTcStateDestroyExtSpec)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivAddDeclIndWpBase (LkInductNoHookShadow)
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB TcInferPreCastB TrExprCohSub LkExprLevelsBound lkExprLC)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2DriverWpTop (lkSfV2SingleFileStd3Abi)
open UnivV2DriverBodyCloseChain (lkSfV2AdPostFns)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsStage13SemTc (v2Obs_tcCastMeta_stage3_of_gEnvIndState)
open UnivV2IndObsStage13SemProps
open UnivV2IndObsStage13SemTop (v2ObsIndStage1Sem)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeClean
open UnivV2IndObsWireBase UnivV2IndObsWirePos UnivV2IndObsWireTop
open UnivV2IndObsDriverWit UnivV2IndObsDriverStep
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfBytesSoundDeclContainsCastB8 lkSfV2SingleFileStd3DeclContainsPost)
open UnivV2Tc4DischargeInv (v2ModeVTc4EntrySoundLe)
open UnivV2All5Tc4FuseWalk UnivV2All5Tc4FuseTop
open UnivV2IndObsSemCloseTdOk UnivV2IndObsSemCloseTc
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv
  sfV2IndCanonPreEnv

/-! ## 1. Minimal Reduced Stage-3 Premise & Full `v2ObsWireIndStage3Sem` Discharge -/

public section

/-- **Minimal Reduced Stage-3 Compiled TC Premise (`v2IndSemS3Reduced`):**
isolates the ONLY remaining compiled TC wrapper obligations of `v2ObsWireIndStage3Sem` once
`v2IndSem_s3TdOkProps` (`6/6` cache laws), `v2IndSem_tcEnsureSort_sort_of_canon` (`.sort`
fast-path), and all `10` pure/meta Stage-3 conjuncts (`hNE`, `hOkV`, `hCoh`, `hNonLit`,
`hProjNoOcc`, `hCanonHooks`, `hParAl`, `hResB`, `hTyEquiv`, `hF8`, `hDummy`) have been
discharged! -/
@[expose] def v2IndSemS3Reduced (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt pool : BitVec 64) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (declV : LkDecl) : Prop :=
  -- 1. Stage-1 `lk_v2_ind_tc_check` preserves `td.ngPfx ≠ lkKernelFreshName`:
  (∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {origTyE : LkExpr} {lps : List LkName}
      {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    LiveExprIn H origTy origTyE →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
    LiveLpsIn H lparams lps →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) →
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_check" [i64, i64, i64] [i64]
      (st, origTy, lparams, ()) m
      (fun r m' => r.1 ≠ 0#64 → ∀ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' ed td'
          lctxN rest F m' →
        ∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName)
      (fun _ _ _ _ => False)) ∧
  -- 2. Stage-3 compiled TC wrappers on concrete `v2IndSemTdCicOk` (with `.sort` ensure_sort
  --    AND all 6 `v2ObsWireS3TdOkProps` ALREADY DISCHARGED!):
  ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
    (resLvl : VLevel) (okInd : List Nat → Prop) (isKB hasLEB : Bool),
    (∃ np', declV = .inductDecl lps' np' [lkIt] false) →
    v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let budInd := addIndTypesBudget budSub vd0 okInd
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩)
    let tdOk := v2IndSemTdCicOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps' okInd
    -- 2a. `lk_v2_ind_tc_check`:
    (∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps' okInd H lctxN lh .empty →
      v2ObsWireS3CacheReady tdOk pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H origTy origTyE → v2ObsExprNoLet origTyE = true →
      v2ObsExprNoLit origTyE = true →
      lkExprLC origTyE → origTyE.structHasFVar = false →
      origTyE.structHasExprMVar = false → origTyE.structHasLevelMVar = false →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
      LiveLpsIn H lparams lps' →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
      (∀ us, us.length = lps'.length → okInd us →
        TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps'
          (fun i => us.getD i 0) .empty origTyE ∧
        LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' (fun i => us.getD i 0) origTyE) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
        (fun chk m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln chk tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (chk = 0#64 → tmpErr' ≠ 0#32) ∧
            (chk ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady tdOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
              (∃ rE, LiveExprIn H' chk rE) ∧
              ∃ origTyV : VExpr,
                TrExprS envInd lkenvTmp lps' .empty origTyE origTyV ∧
                ∀ us, us.length = lps'.length → okInd us →
                  let v := fun i => us.getD i 0
                  ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps'.length v [] origTyV ty0)) m) ∧
    -- 2b. `lk_v2_ind_tc_is_def_eq`:
    (∀ {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps' okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady tdOk pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H a aE → v2ObsExprNoLet aE = true → v2ObsExprNoLit aE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a →
      lkExprLC aE → TrExprS envInd lkenvTmp lps' Δ aE aV →
      LiveExprIn H b bE → v2ObsExprNoLet bE = true → v2ObsExprNoLit bE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b →
      lkExprLC bE → TrExprS envInd lkenvTmp lps' Δ bE bV →
      (∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps' v Δ
          aE ∧
        TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps' v Δ
          bE ∧
        LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' v aE ∧
        LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' v bE ∧
        ∃ u1 u2, u1.eval v ≤ 8 ∧ u2.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length v
            Δ.toVCtx aV (.sort u1) ∧
          HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length v
            Δ.toVCtx bV (.sort u2)) →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
        [i32] (st, a, b, ()) m
        (fun r m1 => r.1 = 1#32 → ∀ te1 H1 ext1 td1,
          v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te1 H H1 ext ext1 ed td1 lctxN rest F m1 →
          v2ObsWireS3CacheReady tdOk pfxNm ngIdx H1 envRaw ed lctxN td1)
        (fun _ _ _ _ => False)) ∧
    -- 2c. `lk_v2_ind_tc_infer`:
    (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps' okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady tdOk pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H e eE → v2ObsExprNoLet eE = true → v2ObsExprNoLit eE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      lkExprLC eE → TrExprS envInd lkenvTmp lps' Δ eE eV →
      (∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps' v Δ
          eE ∧
        LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' v eE ∧
        TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps' v
          Δ true eE) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
        (fun r m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (r = 0#64 → tmpErr' ≠ 0#32) ∧
            (r ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady tdOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
              ∃ (rE : LkExpr) (rV : VExpr),
                LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
                TrExprS envInd lkenvTmp lps' Δ rE rV ∧
                ∀ us, us.length = lps'.length → okInd us →
                  let v := fun i => us.getD i 0
                  HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps'.length v Δ.toVCtx eV rV ∧
                  ∃ u, u.eval v ≤ 8 ∧
                    HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                      lps'.length v Δ.toVCtx rV (.sort u))) m) ∧
    -- 2d. Non-`.sort` `lk_v2_ind_tc_ensure_sort` (`.sort` already discharged!):
    (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      (∀ uE, dtyE ≠ .sort uE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps' okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady tdOk pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H dty dtyE → v2ObsExprNoLet dtyE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
      lkExprLC dtyE → TrExprS envInd lkenvTmp lps' Δ dtyE dtyV →
      (∀ us, us.length = lps'.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps' v Δ
          dtyE ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length v
          Δ.toVCtx xV dtyV ∧
        ∃ w, w.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length v
            Δ.toVCtx dtyV (.sort w)) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
        (fun se m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (se = 0#64 → tmpErr' ≠ 0#32) ∧
            (se ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady tdOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
              ∃ (uE : LkLevel) (uF : VLevel),
                LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps' uE = some uF ∧
                uF.WF lps'.length ∧
                ∀ us, us.length = lps'.length → okInd us →
                  let v := fun i => us.getD i 0
                  uF.eval v ≤ 8 ∧
                  HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps'.length v Δ.toVCtx xV (.sort uF))) m)

/-- **Complete Stage-3 Discharge (`v2IndSem_stage3Sem_of_reduced`):**
constructs full `v2ObsWireIndStage3Sem` from `v2IndSemS3Reduced` + `GEnvIndState` +
`DefEqsConstInvB` + `EnvFreshAligned` + `v2Obs_noStructProj` + syntactic guards (discharging ALL
`6/6` `v2ObsWireS3TdOkProps`, `.sort` `lk_v2_ind_tc_ensure_sort`, AND all `10` pure/meta
conjuncts)! -/
theorem v2IndSem_stage3Sem_of_reduced
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop),
      (∃ np', declV = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      LkInductNoHookShadow [lkIt] ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (lps' = [] ∧ ¬ resLvl.IsZero) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hRed : v2IndSemS3Reduced L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV) :
    v2ObsWireIndStage3Sem L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV := by
  refine ⟨hRed.1, fun lps' lkIt params indices resLvl okInd _ _ isKB _ _ hasLEB _ hDecl
    h1Ok _ _ _ hItTr _ => ?_⟩
  obtain ⟨hNlTy, hNotLitB, hNoSh, hLeadEqv, hRes8, ⟨hLpsNil, hNonZ⟩, hCtorLvls⟩ :=
    hMeta lps' lkIt params indices resLvl okInd hDecl h1Ok
  have hNoTmp := v2Obs_noStructProj_setConst_ax
    (av := ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩) hNoStruct
  have hMeta3 := v2Obs_tcCastMeta_stage3_of_gEnvIndState (lkenv := lkenv) (lps := lps')
    (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl) (okInd := okInd)
    (isKB := isKB) (hasLEB := hasLEB) S hConst hFresh h1Ok
  obtain ⟨hChk, hDefEq, hInfer, hEsNonSort⟩ :=
    hRed.2 lps' lkIt params indices resLvl okInd isKB hasLEB hDecl h1Ok
  refine ⟨⟨fun _ => True, v2IndSemTdCicOk (fun k => k ≤ 8) _ _ _ lps' okInd, h1Ok.1, trivial,
      v2IndSem_s3TcSound_of_nonSort deps api hL2Sub ro rt pool hL1Le hB128 hMeta3
        hChk hDefEq hInfer hEsNonSort,
      fun _ _ _ => v2Obs_trExprCohSub_of_noStructProj hNoTmp,
      v2IndSem_nonLit_of_bool hNotLitB,
      fun _ _ hProj => False.elim (v2Obs_not_trProj_of_noStructProj hNoTmp hProj),
      hCtorLvls isKB hasLEB,
      fun vCtors hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap hNoSh,
      v2IndSem_ctorParamAlign_of_eqv hNoStruct hNlTy hItTr hLeadEqv⟩,
    hRes8,
    fun {ls1 ls2 U' v'} hl1 hl2 hwf1 hwf2 heq hok => by
      subst hLpsNil
      exact v2Obs_tyEquiv_mono h1Ok hRes8 hl1 hl2 hwf1 hwf2 heq hok,
    fun vCtors _ _ h3 => v2IndSem_fieldSorts_le8_of_nonZero hRes8 h3 hNonZ,
    fun _ => by
      subst hLpsNil
      exact v2Obs_dummyLvl_mono h1Ok.2.1 hRes8⟩

/-! ## 2. Wired Arch-Free `v2IndObsAdAddIndLeaf`, `check_decl_hooks`, & All-5 Single-File Closure -/

/-- **Reduced Wired Discharge of `v2IndObsAdAddIndLeaf` (`v2IndSem_adAddIndLeaf_of_reduced`):**
discharges `v2IndObsAdAddIndLeaf` directly from `v2IndSemS3Reduced` (ZERO `v2ObsWireS3TdOkProps`,
ZERO `.sort` `ensure_sort`, ZERO `hNonEasy`, ZERO `hFieldBr`, ZERO `hSync`, ZERO `hMkLoc`,
ZERO `hLctxPar`, ZERO `hCoh`, ZERO `hProjNoOcc`, ZERO `hNonLit`, ZERO `hCanonHooks`, ZERO `hParAl`,
ZERO `hTyEquiv`, ZERO `hF8`, ZERO `hDummy`!) via `v2IndObs_adAddIndLeaf_of_wire`! -/
theorem v2IndSem_adAddIndLeaf_of_reduced
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      LkInductNoHookShadow [lkIt] ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (lps' = [] ∧ ¬ resLvl.IsZero) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1Sem : v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU)
    (hS3Red : v2IndSemS3Reduced L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hPreInd : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
          ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False)) :
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 :=
  v2IndObs_adAddIndLeaf_of_wire deps apiPlain hL2Sub ro Ψ_ad hΨm hL1Ro hB128 hL1Wf hSemM hSemA
    hΨAI S hConst hMpzB hIndGuard hTdNg hS1Sem
    (v2IndSem_stage3Sem_of_reduced deps apiPlain hL2Sub ro rt 0#64 hL1Ro hB128 S hConst hFresh
      hNoStruct hMeta hS3Red)
    hPreInd

/-- **Aligned `lk_sf_v2_check_decl_hooks` Reduced Inductive Closure
(`v2IndSem_checkDeclHooks_ind_of_reduced`):**
wires `v2IndSem_adAddIndLeaf_of_reduced` directly into `v2IndObs_checkDeclHooks_ind_of_leaf` on
real compiled `lk_sf_v2_check_decl_hooks`! -/
theorem v2IndSem_checkDeclHooks_ind_of_reduced
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv)
    (hGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      LkInductNoHookShadow [lkIt] ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (lps' = [] ∧ ¬ resLvl.IsZero) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hS1 : v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU)
    (hS3Red : v2IndSemS3Reduced L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hAt : ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      pAI ≠ 0#64 → dP ≠ 0#64 → lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
      LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
      v2AlignEnvInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ed_i →
      v2AlignTcInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw envRaw td_i →
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkEnvDataReflectsLkEnv H1 ed_i lkenv →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 m3 →
      v2ExtFramedSplit ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) 0#64 stRaw envRaw ed_i td_i
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        ed_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ⋆
        td_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
      LkHeapMpzBoundWf H1 ∧
      (∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) ∧
      v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 => rc = 0#32 →
          ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
            ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
        (fun _ _ _ _ => False))
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) :=
  v2IndObs_checkDeclHooks_ind_wired deps api apiPlain hL2Sub ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro
    hL1RoMod hL1Wf hSemM hSemA hShortNm hGd hΨAdM hΨAdA hM0 hB hBP128 hAdRo hAdOps S hConst
    hGuard hS1
    (v2IndSem_stage3Sem_of_reduced deps apiPlain hL2Sub ro rt 0#64 hL1RoMod hBP128 S hConst
      hL.2.2.1 hNoStruct hMeta hS3Red)
    hAt hrt hne hld hrtD hE hT hI hCl hBlk hSp hL hm

/-- **Unified All-5-Declaration-Kinds Arch-Free Theorem with Reduced Stage-3 Premise
(`v2IndSem_checkSingleFileStd3_all5_tc4Le_reduced_closed`):**
instantiates `v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed` over
`lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena` (covering 100% of malformed streams,
empty `[]`, ALL bound-8 non-inductive streams, ALL inductive-only streams, `[Eq, quotDecl]`, AND
mixed all-5 streams such as `[idProp, idPropThm, Nat]`), executing LIVE Kissat Mode-V
(`hooks = blk + 400#64 ≠ 0#64`), and discharging the inductive leaf via
`v2IndSem_adAddIndLeaf_of_reduced` (eliminating ALL `6/6` `v2ObsWireS3TdOkProps`, `.sort`
`lk_v2_ind_tc_ensure_sort`, `hNonEasy`, `hFieldBr`, `hSync`, `hMkLoc`, `hLctxPar`, `hCoh`,
`hProjNoOcc`, `hNonLit`, `hCanonHooks`, `hParAl`, `hTyEquiv`, `hF8`, and `hDummy`!). -/
theorem v2IndSem_checkSingleFileStd3_all5_tc4Le_reduced_closed
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64) (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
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
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hIndRed : ∀ {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
        {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
        {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
        {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {extCO : AllocMap}
        {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
        {mH_i m3 : Mem 64},
      rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      pAI ≠ 0#64 → dP ≠ 0#64 → lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
      LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
      v2AlignEnvInv (H1, extCO) envRaw ed_i → v2AlignTcInv (H1, extCO) stRaw envRaw td_i →
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkEnvDataReflectsLkEnv H1 ed_i lkenv →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H1 m3 →
      v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
        ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
      (oc = (fun _ _ _ _ _ _ => False) ∧
        GEnvIndState boundedHierarchy8 budSub env ∧ DefEqsConstInvB budSub env ∧
        v2Obs_noStructProj lkenv ∧ LkHeapMpzBoundWf H1 ∧
        (∀ lps' np' lkIt,
          LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
          V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
          v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
          v2ObsExprNoLet lkIt.type = true ∧
          (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true)) ∧
        (∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
            (resLvl : VLevel) (okInd : List Nat → Prop),
          (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
          v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
          v2ObsExprNoLet lkIt.type = true ∧ v2IndSemNotLitName lkIt.name = true ∧
          LkInductNoHookShadow [lkIt] ∧
          (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
          (∀ us, us.length = lps'.length → okInd us →
            resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
          (lps' = [] ∧ ¬ resLvl.IsZero) ∧
          (∀ (isKB hasLEB : Bool),
            let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
            let vd0 : VInductDecl :=
              { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
              , largeElim := hasLEB, isK := isKB }
            ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → okInd us →
              LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
                (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type)) ∧
        (∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) ∧
        v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU ∧
        v2IndSemS3Reduced L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
          (.inductDecl lps np tys isU) ∧
        v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
          (fun (rc, ()) m4 => rc = 0#32 →
            ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
              v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
                (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
              ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
              ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
          (fun _ _ _ _ => False)))
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena)
      lkSfV2SingleFileStd3DeclContainsPost
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  have hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP := by
    have hEq : tcMemSafeDagConst 0 = sfTcSoundBudgetC 0 := by decide
    rwa [hEq]
  refine v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed api apiPlain ro
    Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hStInit hStDest hHkInit hΨAdM
    hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hPresL2 hMonoL2 hΨNb hCkM hDqM hTbl hTblAddr
    hCntAddr hCntMem hMvAddr hMvNe hMvMem hMvLenAddr hMvLenMem hCbAddr hExAddr hB hBP hPresPlain
    hMonoPlain hPresΨ hCb0 hTblNe hCb
    (fun hRo => ⟨(hAdRo hRo).1, (hAdRo hRo).2.1, (hAdRo hRo).2.2.1⟩) hAdOps hTc4 ?_
    hSlabFit hArenaFit
  intro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP cCap oCap lps np tys isU
    budSub bud oc lkenv env H1 extCO ex_i hBag_i rest_i ed_i td_i mH_i m3
    h1 h2 h3 h4 h5 h6 hRo h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  obtain ⟨hOc, S, hConst, hNoS, hMpz, hGrd, hMt, hNg, hS1, hS3R, hPre⟩ :=
    hIndRed h1 h2 h3 h4 h5 h6 hRo h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  subst hOc
  exact v2IndSem_adAddIndLeaf_of_reduced deps apiPlain hL2Sub ro Ψ_ad hΨm hL1RoMod hBP128 hL1Wf
    hSemM hSemA (hAdRo hRo).2.2.2 S hConst h15.2.2.1 hNoS hMpz hGrd hMt hNg hS1 hS3R hPre
    h1 h2 h3 h4 h5 h6 hRo h8 h9 h10 h11 h12 h13 h14 h15 h16 h17

/-- **Concrete Polymorphic `List.{u} : Type u → Type u` (`nil`, `cons`) `LkInductiveType`:**
genuinely polymorphic (`lps = [u]`, `nparams = 1`, recursive!) test fixture for our `0`-hyp
arch-free and X64 witnesses. -/
@[expose] def v2IndSemListLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let typeU := LkExpr.sort (.succ lu)
  let listNm := lkStrName1 "List"
  let listC := LkExpr.const listNm [lu]
  let listA := LkExpr.app listC (.bvar 0)
  let nilTy := LkExpr.forallE (lkStrName1 "A") typeU listA .implicit
  let consTy :=
    LkExpr.forallE (lkStrName1 "A") typeU
      (LkExpr.forallE (lkStrName1 "hd") (.bvar 0)
        (LkExpr.forallE (lkStrName1 "tl") (LkExpr.app listC (.bvar 1))
          (LkExpr.app listC (.bvar 2)) .default) .default) .implicit
  { name := listNm
  , type := LkExpr.forallE (lkStrName1 "A") typeU typeU .default
  , ctors :=
    [ { name := .str listNm "nil".toUTF8.toList, type := nilTy }
    , { name := .str listNm "cons".toUTF8.toList, type := consTy } ]
  , isImpredicative := false, isK := false
  , hasProjections := false, hasEta := false, hasLargeElim := true }

end

/-! ## 3. Private Concrete Witness `Sf5StageCanonDeps` / `SfL2BudgetApi` Scaffold -/

private theorem sc_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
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

private theorem sc_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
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

private theorem sc_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem sc_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (sc_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem sc_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := sc_semAt_mono
  hbmono := sc_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem sc_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem sc_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [sc_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact sc_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem sc_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem sc_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) sc_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) sc_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [sc_wit_l2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, sc_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => sc_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      sc_wit_disj hD.1.1.1.2 a ha b (by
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
  hSemPlainMono Γ₁ Γ₂ hle := sc_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := sc_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := sc_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := sc_semAt_xMono Γ₀ hX _

/-! ## 4. Compile-Time `MetaM`-Verified `0`-Hyp Master Witness (`Nat` & Polymorphic `List.{u}`) -/

public section

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis Arch-Free Master Witness
(`v2IndObsSemClose_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
conjunct non-trivial):**
constructively certifies (with ZERO binders!) on real compiled
`Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro`:
1. **`6/6` `v2ObsWireS3TdOkProps`** on concrete `v2IndSemTdCicOk` for BOTH monomorphic
   **`Nat : Type`** AND polymorphic **`List.{u} : Type u → Type u`**;
2. **Real compiled `lk_v2_ind_tc_ensure_sort` (Conjunct 10 on `.sort`)** on `Γpre` via
   `v2IndSem_tcEnsureSort_sort_of_canon` for `Nat` (`0` semantic TC hyps);
3. **Real compiled `lk_v2_ind_tc_whnf` (`v2ObsIsPiSort`)** on `Γpre` via
   `v2IndSem_tcWhnf_piSort_cacheReady_of_canon` for `Nat` (`0` semantic TC hyps);
4. **Real compiled `lk_v2_ind_tc_infer` (`.fvar` field)** on `Γpre` via
   `v2IndSem_tcInfer_fvar_of_canon` for polymorphic `List.{u}` (`0` semantic TC hyps);
5. **Pure Stage-3 meta-discharges** on BOTH `Nat` AND polymorphic `List.{u}`:
   `v2IndSem_nonLit_of_bool`, `v2IndSem_ctorParamAlign_of_eqv` (`params = []` on `Nat` AND
   `params = [Type u]` on `List.{u}`!), `v2Obs_noStructProj ({} : LkEnv)`, and
   `v2Obs_canonHooksOk_of_noShadow`;
6. **Concrete mixed all-5 stream `[idProp, idPropThm, Nat]`** (`v2All5BothNatLksfBytes`): exact
   decoding, membership in `lkSfV2SingleFileStd3NoMDataAll5FusedDom`, AND constructive
   `SfBytesSoundDeclContainsCastB8`! -/
theorem v2IndObsSemClose_archFree_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let vItNat0 : VInductType := ⟨lkNameToVName v2ObsNatLkIt.name, [], []⟩
    let vdNat0 : VInductDecl := v2Obs_singleVd 0 [] vItNat0 (.succ .zero) true false
    let envNatInd := vdNat0.addIndTypes Spec.VEnv.empty
    let budNatInd := addIndTypesBudget VBudget.empty vdNat0 (v2Obs_okInd1 [])
    let lkenvNatTmp := ({} : LkEnv).setConst
      (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩)
    let tdNatOk := v2IndSemTdCicOk (fun k => k ≤ 8) budNatInd envNatInd lkenvNatTmp []
      (v2Obs_okInd1 [])
    let uNm := lkStrName1 "u"
    let vItList0 : VInductType := ⟨lkNameToVName v2IndSemListLkIt.name, [], []⟩
    let vdList0 : VInductDecl :=
      v2Obs_singleVd 1 [.sort (.succ (.param 0))] vItList0 (.succ (.param 0)) true false
    let envListInd := vdList0.addIndTypes Spec.VEnv.empty
    let budListInd := addIndTypesBudget VBudget.empty vdList0 (v2Obs_okInd1 [uNm])
    let lkenvListTmp := ({} : LkEnv).setConst
      (.axInfo ⟨⟨v2IndSemListLkIt.name, [uNm], v2IndSemListLkIt.type⟩, false⟩)
    let tdListOk := v2IndSemTdCicOk (fun k => k ≤ 8) budListInd envListInd lkenvListTmp [uNm]
      (v2Obs_okInd1 [uNm])
    -- 1. `6/6` `v2ObsWireS3TdOkProps` on BOTH `Nat` and polymorphic `List.{u}`:
    v2ObsWireS3TdOkProps witRt 0#64 tdNatOk ∧
    v2ObsWireS3TdOkProps witRt 0#64 tdListOk ∧
    -- 2. Real compiled `lk_v2_ind_tc_ensure_sort` (`.sort` fast-path, Conjunct 10) on `Nat`:
    (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32} {H : LkHeapMap}
        {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {uE : LkLevel} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H envRaw ed lctxN td →
      LiveExprIn H dty (.sort uE) →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
      TrExprS envNatInd lkenvNatTmp [] Δ (.sort uE) dtyV →
      (∀ us, us.length = 0 → v2Obs_okInd1 [] us →
        let v := fun i => us.getD i 0
        HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
          Δ.toVCtx xV dtyV ∧
        ∃ w, w.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
            Δ.toVCtx dtyV (.sort w)) →
      v2Call1 Γpre "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
        (fun se m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            td'.ngPfx = td.ngPfx ∧
            ∃ (uE' : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE') ∧ lkLevelToVLevel [] uE' = some uF ∧ uF.WF 0 ∧
              ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
                let v := fun i => us.getD i 0
                uF.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
                  Δ.toVCtx xV (.sort uF))) m) ∧
    -- 3. Real compiled `lk_v2_ind_tc_whnf` (`v2ObsIsPiSort`) preserving `v2ObsWireS3CacheReady`:
    (∀ {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
        {pfxNm : LkName} {ngIdx : BitVec 64} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln te H ext ed td lctxN rest F m →
      v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H envRaw ed lctxN td →
      LiveExprIn H e eE → v2ObsIsPiSort eE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      v2Call1 Γpre "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
        (fun r m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
          td'.ngPfx = td.ngPfx ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE)) m) ∧
    -- 3. Real compiled `lk_v2_ind_tc_infer` (`.fvar`) on polymorphic `List.{u}`:
    (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
        {Δ : VLCtx} {fid : LkName} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      v2ObsLctxAllCdeclNoLet H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budListInd envListInd lkenvListTmp [uNm]
        (v2Obs_okInd1 [uNm]) H lctxN lh Δ →
      (∀ entry ∈ Δ.entries, ∃ f A, entry = (some f, .vlam A)) →
      v2ObsTcCachesReady H envRaw ed lctxN td →
      LiveExprIn H e (.fvar fid) →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      TrExprS envListInd lkenvListTmp [uNm] Δ (.fvar fid) eV →
      v2Call1 Γpre "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
        (fun r m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsTcCachesReady H' envRaw ed lctxN td' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
              TrExprS envListInd lkenvListTmp [uNm] Δ rE rV ∧
              ∀ us, us.length = 1 → v2Obs_okInd1 [uNm] us →
                let v := fun i => us.getD i 0
                HasTypeCastB (fun k => k ≤ 8) budListInd envListInd (fun _ _ _ _ _ _ => False)
                  1 v Δ.toVCtx eV rV ∧
                ∃ u, u.eval v ≤ 8 ∧
                  HasTypeCastB (fun k => k ≤ 8) budListInd envListInd (fun _ _ _ _ _ _ => False)
                    1 v Δ.toVCtx rV (.sort u))) m) ∧
    -- 4. Pure Stage-3 meta-discharges on BOTH `Nat` AND polymorphic `List.{u}`:
    (v2Obs_noStructProj ({} : LkEnv) ∧
      v2IndSemNotLitName v2ObsNatLkIt.name = true ∧
      v2IndSemNotLitName v2IndSemListLkIt.name = true ∧
      V2IndObsCtorParamAlign Spec.VEnv.empty ({} : LkEnv) [] v2ObsNatLkIt [] [] (.succ .zero)
        false true ∧
      V2IndObsCtorParamAlign Spec.VEnv.empty ({} : LkEnv) [uNm] v2IndSemListLkIt
        [.sort (.succ (.param 0))] [] (.succ (.param 0)) false true) ∧
    -- 5. Concrete mixed all-5 stream `[idProp, idPropThm, Nat]` soundness:
    (sfDecodeFilePure v2All5BothNatLksfBytes =
        some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl] ∧
      lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
        #[v2All5BothNatLksfBytes] = true ∧
      SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes) := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hNoEmpty : v2Obs_noStructProj ({} : LkEnv) := fun _ _ h => by simp [LkEnv.find?] at h
  have hListCl : (v2Obs_singleVd 1 [.sort (.succ (.param 0))]
      ⟨lkNameToVName v2IndSemListLkIt.name, [], []⟩ (.succ (.param 0)) true false).addIndTypes
      Spec.VEnv.empty |>.Closed := by
    refine ⟨fun nm c hc => ?_, fun df hd => by
      simp [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw,
        Spec.VEnv.empty] at hd⟩
    simp only [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw,
      Spec.VEnv.empty, List.foldl] at hc
    split at hc
    · cases hc; simp [VInductDecl.indTypeExpr, VExpr.foralls, VExpr.WF, VExpr.LevelWF,
        VExpr.ClosedN, VLevel.WF]
    · cases hc
  have hListTr : TrExprS Spec.VEnv.empty ({} : LkEnv) [lkStrName1 "u"] .empty v2IndSemListLkIt.type
      (VExpr.foralls ([.sort (.succ (.param 0))] ++ []) (.sort (.succ (.param 0)))) := by
    have hu : lkLevelToVLevel [lkStrName1 "u"] (.succ (.param (lkStrName1 "u"))) =
        some (.succ (.param 0)) := by
      simp [lkLevelToVLevel, lkLookupParamIdx]
    exact .forallE (.sort hu) (.sort hu)
  have hListLead : ∀ c ∈ v2IndSemListLkIt.ctors,
      v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type c.type = true := by
    intro c hc
    simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      simp [v2IndSemLeadForallDomsEqv, v2IndSemListLkIt, v2Obs_eqv_refl]
  have hNatNeQ : lkNameToVName v2ObsNatLkIt.name ≠ vNameQuot := by
    intro h; injection h with _ h2
    rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2
    revert h2; decide
  have hNatNeQM : lkNameToVName v2ObsNatLkIt.name ≠ vNameQuotMk := by
    intro h; injection h with h1 _; cases h1
  have hNat1Ok : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) []
      v2ObsNatLkIt [] [] (.succ .zero) (v2Obs_okInd1 []) :=
    ⟨v2Obs_okInd1_nonempty [], trivial, rfl, rfl, ⟨hNatNeQ, hNatNeQM⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hMetaNat := v2Obs_tcCastMeta_stage3_of_gEnvIndState (lkenv := ({} : LkEnv)) (lps := [])
    (lkIt := v2ObsNatLkIt) (params := []) (indices := []) (resLvl := .succ .zero)
    (okInd := v2Obs_okInd1 []) (isKB := false) (hasLEB := true)
    (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
    (fun _ _ hd => False.elim hd) (fun _ _ => rfl) hNat1Ok
  refine ⟨v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _,
    v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _,
    fun hPre hRdy hLive hReach hTr hTyAll =>
      v2IndSem_tcEnsureSort_sort_of_canon sc_wit_deps sc_wit_api sc_wit_l2Sub witV2Ro witRt 0#64
        hL1Le hB128 hMetaNat (v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _) hPre hRdy hLive hReach
        hTr hTyAll,
    fun hPre hRdy he hPiS heR =>
      v2IndSem_tcWhnf_piSort_cacheReady_of_canon sc_wit_deps sc_wit_api sc_wit_l2Sub witV2Ro witRt
        0#64 hL1Le hB128 (v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _) hPre hRdy he hPiS heR,
    fun hPre hAllCd hNoDup hLctxOk hNamed hRdy he heR hTr =>
      v2IndSem_tcInfer_fvar_of_canon sc_wit_deps sc_wit_api sc_wit_l2Sub witV2Ro witRt 0#64 hL1Le
        hB128 hListCl hPre hAllCd hNoDup hLctxOk hNamed hRdy he heR hTr,
    ⟨hNoEmpty, by t_kernel_rfl, by t_kernel_rfl,
     v2Obs_ctorParamAlign_nil _ _ _ _ _ _ _ _,
     v2IndSem_ctorParamAlign_of_eqv hNoEmpty rfl hListTr hListLead⟩,
    v2All5BothNat_decode, v2All5BothNat_dom, v2All5BothNat_sound_constructive⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2IndObsSemClose_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2IndObsSemClose_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2IndObsSemClose_archFree_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2IndObsSemCloseTop OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2IndSemS3Reduced
#assert_std3 v2IndSem_stage3Sem_of_reduced
#assert_std3 v2IndSem_adAddIndLeaf_of_reduced
#assert_std3 v2IndSem_checkDeclHooks_ind_of_reduced
#assert_std3 v2IndSem_checkSingleFileStd3_all5_tc4Le_reduced_closed
#assert_std3 v2IndSemListLkIt
#assert_std3 v2IndObsSemClose_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTop
