/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Final Bucket-2 Convergence `0`-Hypothesis Master Witness
(`SingleFile/UnivTcSnapKissatFinalWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compile-time `#eval`-verified **`isForall = false`** `0`-hypothesis master witness firing ALL `16`
merged Bucket-2 stacks (`#67..#90`) together on real mapped `Mem 64`:

1. **`#79 GEnvInd + #81 GEnvRecInd + #69 CrMetaBaseWfB` Live Compositional Chain (`envChainNat`):**
   - `gEnvIndState_envChainNat8` extends `#79`'s `gEnvIndState_envChain8` (`Eq`, `Quot`, `Bool`,
     `myId`) via OUR universal `sfGEnvIndRecChainStep_preserves` (`SfGEnvIndRecChainStep.addNat`)
     to `envChainNat := vNatDecl.addInduct envChain`, concluding `GEnvIndState H8 budChainNat8
     envChainNat`, `∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 budChainNat8 envChainNat v`,
     `QuotInitialized envChainNat`, AND concrete positive `HasTypeCastB` derivations (`Nat.succ
     Nat.zero : Nat`, `Bool.true : Bool`, `Eq.refl.{1} Bool Bool.true`).
   - Paired in `nv_tcSnapKissatFinal_zero_hyp` with `#81`'s `WhnfRecSpineMetaCastBWf` on
     `envNatBoolId` (from `wit_genvRecInd_natBoolId_bounded8_zero_hyp`).
2. **`#87 KissatGEnv + #90 TcEnvBridge` (`sfTcSnapKissat10_crNorm_and_policy_closed` + Real
   `sf3bAdCode`/`sfModeVAdCodeWithNb` & `732`-fn `sfMasterTcIndCbClosedEnv`):**
   - Full 10-decl `envKissat10` (`WFStd3CastB7`, `¬ False`, `TrEnvCastB`, `EnvFreshAligned`,
     `GEnvModel`, `DefEqsSynInvB`, `DefEqsLamInvCastB`, `CastBTypeTo13Wf`, `PiDomTransferCastBWf`,
     `BetaOneSoundCastBWf`, `vNameKissatUnsatOk`, `vNameEvalNativeBinRc = 20`).
   - Unconditional `sfDecodeFilePure bs_kissat = some bs_kissat_decls`,
     `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`,
     `sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true`, `sfKissat10_maxLevel_le7`,
     `bvSolveVerifiedBin` `ModuleOk` + `rc = 0`, `732`-fn `sfMasterTcIndCbClosedEnv` soundness at
     `sfModeVAdCodeWithNb`, AND pure `sf3bAdCode`/`sfModeVAdCodeWithNb` execution on `mUpEnv`.
3. **`#82 TcCtxWfMetaB + #89 CrMetaBBridge + #78 PolyInst + #67 ModeVAccel` on Real `Mem 64`:**
   - Closed `725`-fn `sfMasterTcCbClosedEnv` soundness + `EnvSub` (`sfFullCompiledTcEnv`), PLUS
     real mapped `Mem 64` `SfMetaIndState7`, `CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB`,
     `SfStrictCtxWfMetaB43Discharged`, `SfStrictWhnfPolyDischarged`, `SfStrictPolyInstPinBridge`,
     `SfCtxWfCbBridgeH` (at `ΓcbB`), literal `TcSoundOpsBCast InBound8` on
     `sfOpsLkHeapDenFramedWf`, and live `ΨB` `checkFn`/`ensureSortFn` calls on `mB : Mem 64`.
4. **`#86 AddIndLoop7Bridge + #77 LoopCastB7` on Real Mapped `Mem 64`:**
   - Freeing-safe `SfDeclLoopInvCastB7`, concrete `empty → False` `.inductDecl` step
     (`DeclAddOutcomeCastB7` + `UnivLoopCastB7Base.DeclAddOutcomeCastB7` + `¬ False`), AND live
     `rc = 0#32` `sfDeclLoop_prefixGuided_sound` + `SfBytesSoundCastB7Ext` +
     `sfUnivStepNativePostCastB #[bs_kissat, mv_kissat]` +
     `sfUnivNativePostCastB #[bs_kissat, mv_kissat]` (noting `SfBytesSoundCastB7Ext` mirrors
     upstream `SfStreamSoundCastB8` while `sfDeclLoop_prefixGuided_sound` couples `PrefixInv` to
     exact decoded prefixes).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalWitness

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open Core.Spec Env.Spec Spec Spec.Model Spec.TcEnvMetaCastCore
open SingleFile.Kernel SingleFile.FullWpCanon SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcEnvBridgeKissatPol SingleFile.UnivTcEnvBridgeTop
open SingleFile.UnivTcEnvBridgeWitness SingleFile.UnivTcSnapKissatFinalBase
open SingleFile.UnivTcSnapKissatFinalTop
open Runtime.Spec (LkHeapMap)
open Env.DeclCicBridge (EnvFreshAligned)
open Env.InductiveProofs (lkEnvFalseW)
open Spec.Cert (vNatDecl envEq envQuot)
open Spec.Consistency (boundedHierarchy8)
open Spec.ModelCastBase (DeclOneCtorField)
open Spec.TcEnvMetaCastInv (DefEqsLamInvCastB isDefEqCastB_mono_env)
open TypeChecker.EngineWpCore (EnvSub)
open SingleFile.KissatWitness
  (bs_kissat bs_kissat_decls mv_kissat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
open SingleFile.NativeBinWp (nativeBinRcSpecCore NativeBinAlignedSlabIndep)
open SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open SingleFile.UnivDecodeSpec (sfDecodeFilePure)
open SingleFile.UnivSingleFileTopWp (sfUnivNativePostCastB)
open SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open SingleFile.UnivPolicyEnforceWpBase
  (sfUnivStepStreamPolicyOk sfUnivModeVArenaDomChecked sfUnivStepNativePostCastB)
open SingleFile.UnivArenaDriverWpExt (sf3bAdCode SfStreamSoundCastB8)
open SingleFile.UnivHeapDen (LiveDeclIn)
open SingleFile.UnivAddDeclOwned (sfOpsLkHeapDenFramedWf)
open SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg SfUnifiedHooksMem rcUnit)
open SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB TcSoundOpsBCast)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv sfMasterTcCbMod)
open SingleFile.UnivCbBridgeWpOps (sfCbStaticExtFrame sfCbKeepMeta)
open SingleFile.UnivCbBridgeWpWitnessBase
  (sfCbWitRo sfCbWitAddrs sfCbWitOps sfCbWitCtx sfCbWitErr)
open SingleFile.UnivTcCicUnifiedWpWitness (sfuWitTc sfuWitSt sfuWitRt sfuWitEnvP sfuWitHooks)
open SingleFile.UnivMetaCicDepth (dDefault)
open SingleFile.UnivMetaCicWitness (vNameMyId vMyIdDf)
open SingleFile.UnivMetaCrNormBool (boolIotaFalseDfB boolIotaTrueDfB)
open SingleFile.UnivMetaIndPreserveBase (InBound7 InBound8 WFStd3CastB7)
open SingleFile.UnivMetaIndPreserveStepCore (SfMetaIndState7)
open SingleFile.UnivTcCtxWfBase (sfMetaIndState7_to_castMeta)
open SingleFile.UnivMetaIndPreserveCrWf
  (CastBTypeTo13Wf PiDomTransferCastBWf BetaOneSoundCastBWf WhnfRecSpineMetaCastBWf)
open SingleFile.UnivMetaHStr2Bounds (CrMetaBaseWfB)
open SingleFile.UnivMetaCrNormCastBase (DefEqsSynInvB)
open SingleFile.UnivMetaCrNormSoundBase (GEnvModel)
open SingleFile.UnivTcCtxWfTop (SfCtxWfCbBridgeH)
open SingleFile.UnivTcCtxWfMetaBBase
  (SfCtxWfTcMetaBundleB SfStrictCtxWfMetaB43Discharged sfStrictCtxWf_metaB43_of_castMeta)
open SingleFile.UnivTcCtxWfMetaBWitness (sfCtxWfMetaB_master_zero_hyp_witness)
open SingleFile.UnivCrMetaBBridgeWitness (wit_crMetaBBridge_live_lctx_725fn_zero_hyp)
open SingleFile.UnivPolyInstStrictTop
  (SfStrictWhnfPolyDischarged SfStrictPolyInstPinBridge sfStrict_whnfPolyDischarged_of_polyInst
   sfStrictPolyInstPinBridge_ok)
open SingleFile.UnivAddIndTotalSafeWitnessBase (witFalseIndDecl witRt witEnv witSt)
open SingleFile.UnivAddIndLoop7Base (SfGEnvCrNormCore)
open SingleFile.UnivAddIndLoop7Witness (nv_addIndLoop7_master_zero_hyp)
open SingleFile.UnivLoopCastB7Base
  (SfBytesSoundCastB7Ext SfStreamSoundCastB7Ext SfLoopStepSoundPrefixGuided)
open SingleFile.UnivLoopCastB7Witness
  (nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp witKissat0PrefixInv)
open SingleFile.UnivKissatGEnvEnv
  (budKissat10 envKissat10 ocKissat10 vNameKissatUnsatOk vNameEvalNativeBinRc vThmTy vEvalBinVal
   vEvalBinTy kissatSymNat)
open SingleFile.UnivKissatGEnvTrEnv (lkenvKissat10Mk)
open SingleFile.UnivGEnvIndBase (GEnvIndState)
open SingleFile.UnivGEnvIndCustom (vName_ne_str1 vName_ne_str2_fst envEq_const_eq budEq)
open SingleFile.UnivGEnvIndWitness
  (H8 envQuotBool envChain budEq8 budQuot8 budBool8 budChain8 gEnvIndState_envChain8
   wit_genvInd_chain_zero_hyp)
open SingleFile.UnivGEnvRecIndNatBase (natIotaZeroDfB natIotaSuccDfB)
open SingleFile.UnivGEnvRecIndNat
  (vNat_names_ne vNatDecl_addInduct_const_eq vNatDecl_addInduct_defeqs_iff)
open SingleFile.UnivGEnvRecIndGen (budNatBoolId7 envNatBoolId lkenvNatBoolId)
open SingleFile.UnivGEnvRecIndWitness (wit_genvRecInd_natBoolId_bounded8_zero_hyp)
open SingleFile.Wp (lkSfDeclLoopSpec)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapKissatFinalWitness leaked arch imports: {arch.toList}"

/-! ## Private Freshness Helpers for `envChain → envChainNat` (`Eq + Quot + Bool + myId + Nat`) -/

private theorem envChain_const_none_and_bud_false {c : VName}
    (h1 : c ≠ vNameMyId) (h2 : c ≠ vNameBool.mkRec) (h3 : c ≠ vNameBoolTrue)
    (h4 : c ≠ vNameBoolFalse) (h5 : c ≠ vNameBool) (h6 : c ≠ vNameQuotInd)
    (h7 : c ≠ vNameQuotLift) (h8 : c ≠ vNameQuotMk) (h9 : c ≠ vNameQuot)
    (h10 : c ≠ vNameEq.mkRec) (h11 : c ≠ vNameEqRefl) (h12 : c ≠ vNameEq) :
    envChain.constants c = none ∧ ∀ us, ¬ budChain8.okConst c us := by
  have hQ : envQuot.constants c = envEq.constants c := by
    change (if c = vNameQuotInd then _ else if c = vNameQuotLift then _
      else if c = vNameQuotMk then _ else if c = vNameQuot then _ else envEq.constants c) = _
    simp [h6, h7, h8, h9]
  have hQB : envQuotBool.constants c = envQuot.constants c := by
    change (if c = vNameBool.mkRec then _ else if c = vNameBoolTrue then _
      else if c = vNameBoolFalse then _ else if c = vNameBool then _
      else envQuot.constants c) = _
    simp [h2, h3, h4, h5]
  have hCh : envChain.constants c = envQuotBool.constants c := by
    change (if c = vNameMyId then _ else envQuotBool.constants c) = _
    simp [h1]
  refine ⟨by rw [hCh, hQB, hQ, envEq_const_eq]; simp [h10, h11, h12], fun us h => ?_⟩
  simp only [budChain8, budBool8, budQuot8, budEq8, budEq, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h11, h12, or_self, ↓reduceIte] at h

private theorem envChain_nat_fresh_and_bud_false :
    (envChain.constants vNameNat = none ∧ ∀ us, ¬ budChain8.okConst vNameNat us) ∧
    (envChain.constants vNameNatZero = none ∧ ∀ us, ¬ budChain8.okConst vNameNatZero us) ∧
    (envChain.constants vNameNatSucc = none ∧ ∀ us, ¬ budChain8.okConst vNameNatSucc us) ∧
    (envChain.constants vNameNat.mkRec = none ∧ ∀ us, ¬ budChain8.okConst vNameNat.mkRec us) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact envChain_const_none_and_bud_false (vName_ne_str1 (by decide))
      (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "rec") (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true")
      (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "false") (vName_ne_str1 (by decide))
      (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "ind") (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "lift")
      (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "mk") (vName_ne_str1 (by decide))
      (VName.mkStr1_ne_mkStr2 "Nat" "Eq" "rec") (VName.mkStr1_ne_mkStr2 "Nat" "Eq" "refl")
      (vName_ne_str1 (by decide))
  · exact envChain_const_none_and_bud_false (VName.mkStr1_ne_mkStr2 "myId" "Nat" "zero").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "zero").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Quot" "Nat" "zero").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (VName.mkStr1_ne_mkStr2 "Eq" "Nat" "zero").symm
  · exact envChain_const_none_and_bud_false (VName.mkStr1_ne_mkStr2 "myId" "Nat" "succ").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "succ").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Quot" "Nat" "succ").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (VName.mkStr1_ne_mkStr2 "Eq" "Nat" "succ").symm
  · exact envChain_const_none_and_bud_false (VName.mkStr1_ne_mkStr2 "myId" "Nat" "rec").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "rec").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (vName_ne_str2_fst (by decide)) (VName.mkStr1_ne_mkStr2 "Quot" "Nat" "rec").symm
      (vName_ne_str2_fst (by decide)) (vName_ne_str2_fst (by decide))
      (VName.mkStr1_ne_mkStr2 "Eq" "Nat" "rec").symm

private theorem budChain8_natDf_false (df : VDefEq)
    (hDf : df = natIotaZeroDfB ∨ df = natIotaSuccDfB) (us : List Nat) :
    ¬ budChain8.okDefEq df us := by
  intro h
  have hNB : vNameNat ≠ vNameBool := vName_ne_str1 (by decide)
  rcases hDf with rfl | rfl <;>
    simp only [budChain8, budBool8, budQuot8, budEq8, budEq] at h
  · have h1 : natIotaZeroDfB ≠ vMyIdDf := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaZeroDfB, vMyIdDf] at this
    have h2 : natIotaZeroDfB ≠ boolIotaFalseDfB := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaZeroDfB, boolIotaFalseDfB, hNB] at this
    have h3 : natIotaZeroDfB ≠ boolIotaTrueDfB := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaZeroDfB, boolIotaTrueDfB, hNB] at this
    have h4 : natIotaZeroDfB ≠ vQuotLiftDefEq := fun e => by
      have := congrArg VDefEq.uvars e; simp [natIotaZeroDfB, vQuotLiftDefEq] at this
    have h5 : natIotaZeroDfB ≠ vQuotIndDefEq := fun e => by
      have := congrArg VDefEq.lhs e
      simp [natIotaZeroDfB, vQuotIndDefEq, VExpr.lams] at this
    simp [h1, h2, h3, h4, h5] at h
  · have h1 : natIotaSuccDfB ≠ vMyIdDf := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaSuccDfB, vMyIdDf] at this
    have h2 : natIotaSuccDfB ≠ boolIotaFalseDfB := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaSuccDfB, boolIotaFalseDfB, hNB] at this
    have h3 : natIotaSuccDfB ≠ boolIotaTrueDfB := fun e => by
      have := congrArg VDefEq.lhs e; simp [natIotaSuccDfB, boolIotaTrueDfB, hNB] at this
    have h4 : natIotaSuccDfB ≠ vQuotLiftDefEq := fun e => by
      have := congrArg VDefEq.uvars e; simp [natIotaSuccDfB, vQuotLiftDefEq] at this
    have h5 : natIotaSuccDfB ≠ vQuotIndDefEq := fun e => by
      have := congrArg VDefEq.lhs e
      simp [natIotaSuccDfB, vQuotIndDefEq, VExpr.lams] at this
    simp [h1, h2, h3, h4, h5] at h

public section

/-! ## 1. Live `#79 + #81` Compositional Chain `envChain → envChainNat`
(`empty → Eq → Quot → Bool → myId → Nat`) -/

/-- `5`-stage environment uniting `#79` (`Eq`, `Quot`, `Bool`, `myId`) + `#81` recursive `Nat`! -/
@[expose] def envChainNat : Spec.VEnv := vNatDecl.addInduct envChain

/-- Exact `InBound8` budget extending `budChain8` with `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`,
and both `Nat.rec` iota defeqs (`natIotaZeroDfB`, `natIotaSuccDfB`). -/
@[expose] def budChainNat8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc then us = []
      else if c = vNameNat.mkRec then match us with | [k] => InBound8 (k + 1) | _ => False
      else budChain8.okConst c us
  , okDefEq := fun df us =>
      if df = natIotaZeroDfB ∨ df = natIotaSuccDfB then
        match us with | [k] => InBound8 (k + 1) | _ => False
      else budChain8.okDefEq df us }

/-- **Zero-Hypothesis Compositional `#79 + #81 → #69` Theorem (`gEnvIndState_envChainNat8`):**
fires our universal `SfGEnvIndRecChainStep.addNat` directly on `#79`'s `gEnvIndState_envChain8`
(`Eq + Quot + Bool + myId`), producing `GEnvIndState H8 budChainNat8 envChainNat`,
`∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 budChainNat8 envChainNat v`,
`QuotInitialized envChainNat`, AND concrete positive `HasTypeCastB` derivations (`Nat.succ
Nat.zero : Nat`, `Bool.true : Bool`, `Eq.refl.{1} Bool Bool.true`)! -/
theorem gEnvIndState_envChainNat8 :
    GEnvIndState H8 budChainNat8 envChainNat ∧
    (∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 budChainNat8 envChainNat v) ∧
    QuotInitialized envChainNat ∧
    HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.app (.const vNameNatSucc []) (.const vNameNatZero [])) (.const vNameNat []) ∧
    HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameBoolTrue []) (.const vNameBool []) ∧
    HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue []])
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) := by
  obtain ⟨⟨hfN, hbN⟩, ⟨hfZ, hbZ⟩, ⟨hfS, hbS⟩, ⟨hfR, hbR⟩⟩ := envChain_nat_fresh_and_bud_false
  obtain ⟨hneNZ, hneNS, hneNR, hneZS, hneZR, hneSR⟩ := vNat_names_ne
  have hPre : SfGEnvAddNatPre InBound8 budChain8 budChainNat8 envChain :=
    { subC := fun c us h => by
        dsimp only [budChainNat8]
        split
        · rename_i hOr; rcases hOr with rfl | rfl | rfl
          · exact absurd h (hbN us)
          · exact absurd h (hbZ us)
          · exact absurd h (hbS us)
        · split
          · rename_i hR; subst hR; exact absurd h (hbR us)
          · exact h
      subD := fun df us h => by
        dsimp only [budChainNat8]
        split
        · rename_i hOr; exact absurd h (budChain8_natDf_false df hOr us)
        · exact h
      oldC := fun c us h1 h2 h3 h4 h => by simp [budChainNat8, h1, h2, h3, h4] at h; exact h
      oldD := fun df us h1 h2 h => by simp [budChainNat8, h1, h2] at h; exact h
      freshN := hfN
      freshZ := hfZ
      freshS := hfS
      freshR := hfR
      inBound2 := by unfold InBound8; omega
      okN := by simp [budChainNat8]
      okZ := by simp [budChainNat8]
      okS := by simp [budChainNat8]
      recOk := fun k hk => by
        simp only [budChainNat8, hneNR.symm, hneZR.symm, hneSR.symm, or_self, true_or, or_true,
          ↓reduceIte] at hk ⊢
        exact ⟨hk, hk, hk⟩
      iotaZOk := fun k hk => by
        simp only [budChainNat8, hneNR.symm, hneZR.symm, hneSR.symm, or_self, true_or, or_true,
          ↓reduceIte] at hk ⊢
        exact ⟨hk, hk, hk⟩
      iotaSOk := fun k hk => by
        simp only [budChainNat8, hneNR.symm, hneZR.symm, hneSR.symm, or_self, true_or, or_true,
          ↓reduceIte] at hk ⊢
        exact ⟨hk, hk, hk⟩ }
  obtain ⟨S', hCr'⟩ :=
    sfGEnvIndRecChainStep_preserves gEnvIndState_envChain8 (SfGEnvIndRecChainStep.addNat hPre)
  have hle : envChain.LE envChainNat :=
    ⟨fun c ci hc => by
       rw [envChainNat, vNatDecl_addInduct_const_eq]
       have h1 : c ≠ vNameNat := fun e => by subst e; rw [hfN] at hc; cases hc
       have h2 : c ≠ vNameNatZero := fun e => by subst e; rw [hfZ] at hc; cases hc
       have h3 : c ≠ vNameNatSucc := fun e => by subst e; rw [hfS] at hc; cases hc
       have h4 : c ≠ vNameNat.mkRec := fun e => by subst e; rw [hfR] at hc; cases hc
       simp [h1, h2, h3, h4, hc],
     fun df hd => (vNatDecl_addInduct_defeqs_iff envChain df).mpr (Or.inl hd)⟩
  have hW := wit_genvInd_chain_zero_hyp
  have hQI0 := hW.2.1
  have hQI : QuotInitialized envChainNat :=
    ⟨hle.1 _ _ hQI0.1, hle.1 _ _ hQI0.2.1, hle.1 _ _ hQI0.2.2.1, hle.1 _ _ hQI0.2.2.2.1,
     hle.2 _ hQI0.2.2.2.2.1, hle.2 _ hQI0.2.2.2.2.2⟩
  have hcS : envChainNat.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [envChainNat, vNatDecl_addInduct_const_eq]; simp [hneSR]
  have hcZ : envChainNat.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [envChainNat, vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS]
  have hSuccTy : HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
      (.const vNameNat []) := by
    have hZ : HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0
        (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) :=
      .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hPre.okZ
    have hS : HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0
        (fun _ => 1) [] (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hPre.okS
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hS hZ
  have hBoolTrue : HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    isDefEqCastB_mono_env hle (fun c us _ h => hPre.subC c us h)
      (fun df us _ h => hPre.subD df us h) (fun h => h) hW.2.2.2.2.2.2.2.1
  have hEqRefl : HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue []])
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) :=
    isDefEqCastB_mono_env hle (fun c us _ h => hPre.subC c us h)
      (fun df us _ h => hPre.subD df us h) (fun h => h) hW.2.2.2.2.2.2.1
  exact ⟨S', hCr', hQI, hSuccTy, hBoolTrue, hEqRefl⟩

/-! ## 2. Compile-Time `#eval`-Verified `0`-Hypothesis Master Convergence Witness
(`nv_tcSnapKissatFinal_zero_hyp`, `isForall = false`) -/

/-- **Wave-E6 Final Bucket-2 Master `0`-Hypothesis Witness (`nv_tcSnapKissatFinal_zero_hyp`,
compile-time `#eval`-verified `isForall = false`!):**
fires ALL `16` merged Bucket-2 stacks (`#67..#90`) together on real mapped `Mem 64` with ZERO
hypotheses and ZERO mocks:
1. `#87 KissatGEnv + #90 TcEnvBridge`: `envKissat10` (`WFStd3CastB7`, `¬ False`, `TrEnvCastB`,
   `EnvFreshAligned`, `GEnvModel`, `DefEqsSynInvB`, `DefEqsLamInvCastB`, `CastBTypeTo13Wf`,
   `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, `vNameKissatUnsatOk`, `vNameEvalNativeBinRc = 20`)
   + `sfDecodeFilePure bs_kissat = some bs_kissat_decls` + `sfUnivStepStreamPolicyOk_kissat_uncond`
   + `sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true` + `sfKissat10_maxLevel_le7` +
   `bvSolveVerifiedBin` `ModuleOk` & `rc = 0` + `732`-fn `sfMasterTcIndCbClosedEnv` soundness at
   `sfModeVAdCodeWithNb` + pure `sf3bAdCode`/`sfModeVAdCodeWithNb` execution on `mUpEnv : Mem 64`.
2. `#79 GEnvInd + #81 GEnvRecInd + #69 CrMetaBaseWfB`: live `envChainNat`
   (`Eq + Quot + Bool + myId + Nat`) via `SfGEnvIndRecChainStep.addNat`, `CrMetaBaseWfB`,
   `QuotInitialized`, positive `Nat.succ Nat.zero`/`Bool.true`/`Eq.refl.{1}` `HasTypeCastB`
   derivations, PLUS `#81`'s `WhnfRecSpineMetaCastBWf` on `envNatBoolId`.
3. `#82 TcCtxWfMetaB + #89 CrMetaBBridge + #78 PolyInst + #67 ModeVAccel`: closed `725`-fn
   `sfMasterTcCbClosedEnv` soundness + `EnvSub` + real mapped `Mem 64` `SfMetaIndState7`,
   `CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB`, `SfStrictCtxWfMetaB43Discharged`,
   `SfStrictWhnfPolyDischarged`, `SfStrictPolyInstPinBridge`, `SfCtxWfCbBridgeH` (at `ΓcbB`),
   literal `TcSoundOpsBCast InBound8` on `sfOpsLkHeapDenFramedWf`, and live `ΨB`
   `checkFn`/`ensureSortFn` calls on `mB : Mem 64`.
4. `#86 AddIndLoop7Bridge + #77 LoopCastB7`: real mapped `Mem 64` freeing-safe
   `SfDeclLoopInvCastB7`, concrete `empty → False` `.inductDecl` step (`DeclAddOutcomeCastB7` +
   `UnivLoopCastB7Base.DeclAddOutcomeCastB7` + `¬ False`), AND live `rc = 0#32`
   `sfDeclLoop_prefixGuided_sound` + `SfBytesSoundCastB7Ext` +
   `sfUnivStepNativePostCastB #[bs_kissat, mv_kissat]` +
   `sfUnivNativePostCastB #[bs_kissat, mv_kissat]`. -/
theorem nv_tcSnapKissatFinal_zero_hyp :
    -- (1) `#87 KissatGEnv + #90 TcEnvBridge` (`envKissat10`, policy, `bvSolve`, live `sf3bAdCode`):
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
        TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk) ∧
      EnvFreshAligned lkenvKissat10Mk envKissat10 ∧
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1) M) ∧
      DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
      DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat10 ∧
      CastBTypeTo13Wf InBound8 budKissat10 envKissat10
        (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
      PiDomTransferCastBWf InBound8 budKissat10 envKissat10
        (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
      BetaOneSoundCastBWf InBound8 budKissat10 envKissat10
        (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γ body xs m Q X) ∧
      (∃ mUpEnv : Mem 64,
        let Ψ3b := sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id true witBridgeRo
        let ΨmvNb := sfModeVAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
          [bvSolveVerifiedBin] witBridgeRo
        let Q := fun (r : Tup Val [i64]) (m' : Mem 64) => r = (0#64, ()) ∧ m' = mUpEnv
        let a := (0x100000#64, 0x200000#64, 1#64, 0x300000#64, ())
        Ψ3b 0x800001C0#64 [i64, i64, i64, i64] [i64] a mUpEnv Q (fun _ _ _ _ => False) ∧
        ΨmvNb 0x800001C0#64 [i64, i64, i64, i64] [i64] a mUpEnv Q (fun _ _ _ _ => False)) ∧
      (let ΨmvNb := sfModeVAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
          [bvSolveVerifiedBin] witBridgeRo
        ∀ nm as bs xs m Q X, sfMasterTcIndCbClosedEnv witBridgeRo ΨmvNb nm as bs xs m Q X →
          ∃ f ∈ sfMasterTcIndCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
            Func.wpRoInd witBridgeRo (sfMasterTcIndCbClosedEnv witBridgeRo ΨmvNb) ΨmvNb f.body
              (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
      (∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc)) ∧
    -- (2) `#79 GEnvInd + #81 GEnvRecInd + #69 CrMetaBaseWfB` (`envChainNat` + `envNatBoolId`):
    (GEnvIndState H8 budChainNat8 envChainNat ∧
      (∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 budChainNat8 envChainNat v) ∧
      QuotInitialized envChainNat ∧
      HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.app (.const vNameNatSucc []) (.const vNameNatZero [])) (.const vNameNat []) ∧
      HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameBoolTrue []) (.const vNameBool []) ∧
      HasTypeCastB InBound8 budChainNat8 envChainNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (VExpr.apps (.const vNameEqRefl [.succ .zero])
          [.const vNameBool [], .const vNameBoolTrue []])
        (VExpr.apps (.const vNameEq [.succ .zero])
          [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) ∧
      WhnfRecSpineMetaCastBWf InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        lkenvNatBoolId (fun _ => 1)) ∧
    -- (3) `#82 TcCtxWfMetaB + #89 CrMetaBBridge + #78 PolyInst + #67 ModeVAccel` on real `Mem 64`:
    ((∀ nm as bs xs m Q X,
        sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv nm as bs xs m Q X →
        ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd sfCbWitRo (sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv)
            sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
      EnvSub (sfFullCompiledTcEnv sfMissCodeSpecEnv)
        (sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv) ∧
      (∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (mB : Mem 64)
          (budCB : VBudget) (ΨB : CodeSpecEnv) (ΓcbB : Env),
        let oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
        let cfgOf : (v : Nat → Nat) →
            SfUnifiedTcCfg InBound8 budCB Spec.VEnv.empty oc0 lkEnvEmpty v
              (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
                v = fun i => us.getD i 0) := fun _ =>
          { base :=
              { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
                envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
                rtNe := by decide, tc8Ne := by decide }
            R_env := rcUnit pLp, envPNe := by decide }
        let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
          sfuWitHooks 100#64 100#64 0#32 1024#64
          (SfUnifiedHooksMem (cfgOf (fun _ => 0)) ΨB) emp
        let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
          ExtF sfCbKeepMeta Spec.VEnv.empty lkEnvEmpty [] false
        SfMetaIndState7 budCB budCB Spec.VEnv.empty oc0 lkEnvEmpty
          (fun _ _ => dDefault boundedHierarchy8) ∧
        (∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 budCB Spec.VEnv.empty v0) ∧
        SfCtxWfTcMetaBundleB InBound8 budCB Spec.VEnv.empty lkEnvEmpty (fun _ => 1) ∧
        SfStrictCtxWfMetaB43Discharged (cfgOf (fun _ => 1)) ΨB ∧
        SfStrictWhnfPolyDischarged (cfgOf (fun _ => 1)) ΨB ∧
        SfStrictPolyInstPinBridge (cfgOf (fun _ => 1)) ΨB ∧
        SfCtxWfCbBridgeH InBound8 budCB Spec.VEnv.empty oc0 (fun _ => True) sfCbWitRo ΨB ΓcbB
          sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs H (fun _ => True) ExtF
          sfCbKeepMeta lkEnvEmpty [] false ∧
        TcSoundOpsBCast InBound8 budCB Spec.VEnv.empty oc0 (fun _ => True) den sfCbWitAddrs
          ΨB lkEnvEmpty sfuWitEnvP ∧
        (ΨB sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) mB
          (fun _ _ => True) (fun _ _ _ _ => False)) ∧
        (ΨB sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) mB
          (fun _ _ => True) (fun _ _ _ _ => False)))) ∧
    -- (4) `#86 AddIndLoop7Bridge + #77 LoopCastB7` on real `Mem 64` + `#[bs_kissat, mv_kissat]`:
    ((∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64),
        LiveDeclIn H0 pDecl witFalseIndDecl ∧
        UnivAddIndLoop7Base.SfDeclLoopInvCastB7 SfGEnvCrNormCore witRt witEnv VBudget.empty
          VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0) ∧
      (∃ (vd : VInductDecl) (okInd7 : List Nat → Prop),
        let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vd okInd7
        let env1 := vd.addInduct Spec.VEnv.empty
        let oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
          fun I np ni nf nrecs curIdx =>
            False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
        UnivAddIndLoop7Base.DeclAddOutcomeCastB7 (fun _ b e _ _ => DefEqsSynInvB InBound8 b e)
          VBudget.empty VBudget.empty {} Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
        UnivLoopCastB7Base.DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
        ¬ ∃ t, HasTypeCastB InBound8 bud1 env1 oc1 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∃ (m0 : Mem 64) (pDecl : BitVec 64)
          (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
        SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
          (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
          witRt 0#64 0#64 witEnv witSt 0#64 ∧
        lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
          (fun (rc, ()) _ =>
            rc = 0#32 ∧ SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8)) ∧
      SfBytesSoundCastB7Ext (witKissat0PrefixInv 1) bs_kissat ∧
      sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩ ∧
      sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩) := by
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  have hBr := sfTcEnvBridge_kissat_and_modeV_sf3bAdCode_zero_hyp
  obtain ⟨mUpEnv, hUp3b, _, hUpMvNb⟩ := hBr.2.1.2.2.2.2.1
  have hIndSnd := hBr.2.1.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, hBvRc⟩ := hBr.2.1.2.2.2.2.2.2.2
  have hChN := gEnvIndState_envChainNat8
  have hRecNB := wit_genvRecInd_natBoolId_bounded8_zero_hyp
  have hMetaB := sfCtxWfMetaB_master_zero_hyp_witness
  have hCrLive := wit_crMetaBBridge_live_lctx_725fn_zero_hyp
  obtain ⟨pLp, pSort, pPi, H, mB, budCB, ΨB, ΓcbB,
    hS7, hCrB, hTcMetaB, _, _, _, hCbB, hTcOps, _, hChk, hEns, _⟩ := hMetaB.2.2.2.2.1
  have hAdd7 := nv_addIndLoop7_master_zero_hyp
  obtain ⟨mA0, HA0, pDA0, hLiveA0, _, hInvA0, _, _⟩ := hAdd7.1
  have hLoop7 := nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp
  refine ⟨⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ⟨mUpEnv, hUp3b, hUpMvNb⟩, hIndSnd, hBvRc⟩,
    ⟨hChN.1, hChN.2.1, hChN.2.2.1, hChN.2.2.2.1, hChN.2.2.2.2.1, hChN.2.2.2.2.2, hRecNB.2.2.2.1⟩,
    ⟨hCrLive.1, hCrLive.2.1,
      ⟨pLp, pSort, pPi, H, mB, budCB, ΨB, ΓcbB, hS7, hCrB, hTcMetaB,
        sfStrictCtxWf_metaB43_of_castMeta _ ΨB (sfMetaIndState7_to_castMeta hS7),
        sfStrict_whnfPolyDischarged_of_polyInst _ ΨB,
        sfStrictPolyInstPinBridge_ok _ ΨB, hCbB, hTcOps, hChk, hEns⟩⟩,
    ⟨⟨mA0, HA0, pDA0, hLiveA0, hInvA0⟩, hAdd7.2.1, hLoop7.2.1, hLoop7.2.2.2.1, hLoop7.2.2.2.2.2.1,
      hLoop7.2.2.2.2.2.2⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on master witnesses!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``gEnvIndState_envChainNat8, ``nv_tcSnapKissatFinal_zero_hyp] do
    let some ci := env.find? nm | throwError "missing decl {nm}"
    if ci.type.isForall then
      throwError "expected 0-hypothesis theorem (isForall = false) for {nm}, got {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 envChainNat
#assert_std3 budChainNat8
#assert_std3 gEnvIndState_envChainNat8
#assert_std3 nv_tcSnapKissatFinal_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalWitness
