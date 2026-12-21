/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvTop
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
# Wave-E6 Compiled Mode-V `WithNb` Non-Inductive Bridge & Kissat-10 Prefix-Guided Convergence
(`SingleFile/UnivKissat10HookStepModeV`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) compiled Mode-V `WithNb`
step bridge snapping `#67` (`UnivModeVAccelStrictUnfold` `SfStrictModeVAllClosedBundle` with live
`hooks ≠ 0`, `lk_tc_accel_dispatch` + `lk_sf_tc_unfold_definition`, `bvSolveVerifiedBin`), `#82`
(`TcCtxWfMetaB`), `#89` (`CrMetaBBridge`), `#90` (`TcEnvBridge` `sfMasterTcIndCbClosedEnv →
sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on `sf3bAdCodeWithNb`/`sfModeVAdCodeWithNb`), `#93`
(`UnivKissat10TailGEnv`), and `#96` (`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`) together:

1. **Prefix-Indexed Semantic & Compiled Mode-V Packs:**
   - `lkAddDeclFullEntrySpec_mono` (discharges `hInM` unconditionally),
   - `SfKissat10PrefixSemPack` (exact 10-step `PrefixInv 0..10` + `CrMetaBaseWfB`/`GEnvModel`/
     `WFStd3CastB7`/`TrEnvCastB7`/`EnvFreshAligned`/Mode-V decl-10 `bvSolveVerifiedBin = 20` pack),
   - `SfKissat10ModeVNonIndWiring` (compiled `#67 + #82 + #89 + #90 + SF-3a` non-inductive wiring),
   - `SfKissat10IndBridgePackExt` & `SfKissat10IndBridgePackStd` (compiled `.inductDecl` bridge from
     either `SfIndPhase1CompiledBridge7` or `AddIndCoreEntry7` / `SfIndCoreWiringExt`).
2. **Compiled Mode-V `WithNb` Non-Inductive Step Providers & `#93` Tail Integration:**
   - `sfModeV_withNb_allClosed_and_tcOps_of_prefix`,
   - `sfKissat10_tail5_crMetaB_bridge` (`#93` + `#82` + `#89` + `#96`),
   - `sfAddDeclStepProviderPrefixExt_nonInd_modeV_withNb` &
     `sfAddDeclStepProviderPrefixStd_nonInd_modeV_withNb`.
3. **Headline Kissat-10 Prefix-Guided Arena Convergence (`#96` Plug-In):**
   - `sfLoopStepSoundPrefixGuidedExt_kissat10_of_prefixAndInd`,
   - `sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd`,
   - **`sfTcSnapKissat10_modeV_withNb_prefixGuided_of_prefixAndInd`**: yields the full
     `Func.wpRoInd` `sfTcSnapKissat10_modeV_withNb_prefixGuided_closed` conclusion on
     `lk_sf_check_arena_native.body` for `#[bs_kissat, mv_kissat]`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native Std.Alloc.Spec Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Env Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open TypeChecker.EngineWpCore (EnvSub)
open TypeChecker.EngineWpState (SpecMono lkTcEnvVerTag)
open Decode Kernel Wp Wp2 FullWpPlain FullWpL2Api FullWpL1Dec
open FullWpCanon hiding sfCanonΓ_of_L1
open KissatWitness NativeBinCb NativeBinWp NativeBinMulti UnivNativeBinSlabIndepBitblast
open ByteSemBridge
open UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open UnivPolicyEnforceWpBase
open UnivSingleFileTopWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivSingleFileModeVWp
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullAssemblyWpTop
open UnivTcCicUnifiedWpBase UnivTcCbUnifiedBase UnivTcCbUnifiedTop UnivTcZeroAlgBase
open UnivModeVAccelStrictBase UnivModeVAccelStrictUnfold
open UnivSingleFileDeclLoop
open UnivAddIndSnapWpBase UnivAddIndSnapWpInit UnivAddIndSnapWpTop
open UnivMetaCicBase (NoMultiFieldStruct)
open UnivMetaIndPreserveBase UnivMetaIndPreserveStepCore
open UnivMetaHStr2Bounds
open UnivMetaStructEtaWitnessHelpers (lkenvKissat10)
open UnivMetaCrNormCastBase (DefEqsSynInvB)
open UnivMetaCrNormSoundBase (GEnvModel)
open UnivTcCtxWfBase UnivTcCtxWfTop UnivTcCtxWfMetaBBase UnivTcCtxWfMetaBTop
open UnivCrMetaBBridgeTop
open UnivTcEnvBridgeBase UnivTcEnvBridgeTop
open UnivAddIndLoop7Base hiding TrEnvCastB7 DeclAddOutcomeCastB7 SfDeclLoopInvCastB7
open UnivAddIndLoop7Top hiding SfLoopStepSoundCastB7Step
open UnivLoopCastB7Base hiding SfDeclLoopInvCastB7 SfLoopStepSoundCastB7Step
open UnivTcSnapKissatFinalBase UnivTcSnapKissatFinalTop
open UnivKissatGEnvEnv UnivKissat10TailGEnvBase UnivKissat10TailGEnvModel UnivKissat10TailGEnvTop
open UnivKissat10HookStepBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard & `lkAddDeclFullEntrySpec_mono` -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10HookStepModeV leaked arch imports: {arch.toList}"

private theorem envFold_append_single (Γ₀ : Env) (ss : List InductiveNestedWp2.EnvStep)
    (s : InductiveNestedWp2.EnvStep) :
    InductiveNestedWp2.envFold Γ₀ (ss ++ [s]) =
      InductiveNestedWp2.envBind (InductiveNestedWp2.envFold Γ₀ ss)
        s.fn.name s.fn.as s.fn.rs (s.mkSpec (InductiveNestedWp2.envFold Γ₀ ss)) := by
  induction ss generalizing Γ₀ with
  | nil => rfl
  | cons a t ih => exact ih _

public section

/-- Unconditional monotonicity of `lkAddDeclFullEntrySpec` via `lkQuotAddDeclCoreSteps` tail. -/
theorem lkAddDeclFullEntrySpec_mono (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    SpecMono (lkAddDeclFullEntrySpec Γext Ψ ro) := by
  intro ⟨rt, pool, envPtr, declPtr, check, opsPtr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hsp30 : ss = ss.take 30 ++ [⟨lk_env_add_decl, fun Γc =>
      lkCWrapVoidSpec (InductiveNestedWp2.cSpec Γc "lean__add_decl"
        [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩] := rfl
  change InductiveNestedWp2.envFold Γb ss "lk_env_add_decl" _ _ _ m Q1 _ at h
  change InductiveNestedWp2.envFold Γb ss "lk_env_add_decl" _ _ _ m Q2 _
  rw [hsp30, envFold_append_single] at h ⊢
  dsimp only [InductiveNestedWp2.envBind] at h ⊢
  have heq : "lk_env_add_decl" = lk_env_add_decl.name ∧
      [i64, i64, i64, i64, i32, i64] = lk_env_add_decl.as ∧ [i32] = lk_env_add_decl.rs :=
    ⟨rfl, rfl, rfl⟩
  rw [dite_eq_left heq] at h ⊢
  rcases h with ⟨Q3, hS, hQ3⟩
  exact ⟨Q3, hS, fun r m' h3 => himp _ m' (hQ3 r m' h3)⟩

/-! ## 1. Kissat-10 Prefix Semantic Pack, Mode-V Non-Inductive Wiring, & `.inductDecl` Packs -/

/-- **Prefix-Indexed Kissat-10 Semantic Step Pack (`SfKissat10PrefixSemPack`)**:
the clean semantic contract supplied by `SF-E6-Kissat10ModeVSteps` + `#93 UnivKissat10TailGEnv`,
carrying `PrefixInv 0..10`, `SfMetaIndState7`, `GEnvInv`, `CrMetaBaseWfB`, `GEnvModel`,
`DefEqsSynInvB`, non-inductive headroom-7 step preservation on `bs_kissat_decls`, and Mode-V
decl-10 `bvSolveVerifiedBin = 20`! -/
structure SfKissat10PrefixSemPack
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop) : Prop where
  prefix0 :
    PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty
  prefix_to_meta7 : ∀ {idx : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv},
    idx < bs_kissat_decls.length →
    PrefixInv idx budSub bud oc lkenv env →
    (∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem) ∧ GEnvInv budSub bud env oc lkenv
  meta7_to_next : ∀ {idx : Nat} {budSub' bud' : VBudget}
    {oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv' : LkEnv} {env' : Spec.VEnv},
    idx < bs_kissat_decls.length →
    (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') →
    GEnvInv budSub' bud' env' oc' lkenv' →
    PrefixInv (idx + 1) budSub' bud' oc' lkenv' env'
  crMetaB_at : ∀ {idx : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv},
    idx < bs_kissat_decls.length →
    PrefixInv idx budSub bud oc lkenv env →
    ∀ v0, (∀ i, 1 ≤ v0 i) →
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v0 M) ∧
      DefEqsSynInvB InBound8 bud env ∧ CrMetaBaseWfB InBound8 bud env v0
  nonInd_pres : ∀ {idx : Nat} {budSub bud budSubC budC budSubC' budC' : VBudget}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv} {decl : LkDecl},
    idx < bs_kissat_decls.length → bs_kissat_decls[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    budSub.LE budSubC → bud.LE budC →
    WFStd3CastB7 budSub bud env oc →
    UnivLoopCastB7Base.TrEnvCastB7 budSub bud env oc lkenv →
    PrefixInv idx budSub bud oc lkenv env →
    DeclAddOutcomeCastB budSubC budC lkenv env oc decl budSubC' budC' lkenv' env' oc' →
    ∃ budSub7' bud7',
      DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
        budSub7' bud7' lkenv' env' oc'
  decl10_modeV_eval :
    HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy

/-- **Compiled Mode-V `WithNb` Non-Inductive Wiring (`SfKissat10ModeVNonIndWiring`)**:
packages `#67` (`SfStrictModeVAccelSound` + `CodeSpecLe` into `sfModeVAdCodeWithNb ...
[bvSolveVerifiedBin] ro`), `#82` (`SfCtxWfCbBridgeH`), `#90` (`sfFullTcEnv`/`sfAssemblyFullEnv`
into `sfCanonΓ2 ... true ro`), and `SF-3a` (`AddDeclCoreExtCompat` + `SfEnvLiveCore` +
`ExtraLivePinSafe`) across ALL non-inductive indices of `bs_kissat_decls` (`7, 8, 9`)! -/
structure SfKissat10ModeVNonIndWiring
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (ro : RoState)
    (Γext Γcb : Env) (Ψ : RoState → CodeSpecEnv) (Ψtc : CodeSpecEnv)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name
  hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  ext3a : AddDeclCoreExtCompat Γext
  kmF : ∀ (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
    KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)
  envWf3aStd : ∀ (idx : Nat) (decl : LkDecl) (lkenv : LkEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (RoFrame F0 : Mem 64 → Prop) (m3 : Mem 64),
    idx < bs_kissat_decls.length → bs_kissat_decls[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (LkLiveHeapInvCore rt H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    opsRaw.toNat % 8 = 0 ∧
    (∃ Fwf, (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3) ∧
    (lkDeclPinOn decl = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H0 rm live m3)
  cbBridge : ∀ (idx : Nat) (decl : LkDecl) (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    idx < bs_kissat_decls.length → bs_kissat_decls[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
        (st opsRaw : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
        (kept : List (BitVec 64 × BitVec 64)),
        TcCastMeta InBound8 bud env oc lkenv → EnvFreshAligned lkenv env →
        ∃ okVal, LkDeclLevelsBound InBound8 bud env okVal decl ∧
          SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsRaw
            addrs H0 Roots ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) lkenv
            (lkDeclLevelParams decl) (lkDeclPinOn decl)
  modeVAccel : ∀ (idx : Nat) (decl : LkDecl) {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV),
    idx < bs_kissat_decls.length → bs_kissat_decls[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfUnifiedCicMeta InBound8 bud env oc lkenv →
    ∃ Ψmv, CodeSpecLe Ψmv
        (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
      SfStrictModeVAccelSound cfg Ψmv

/-- **Freeing-Safe Kissat-10 `.inductDecl` Bridge Pack (`SfKissat10IndBridgePackExt`)**:
supplies freeing-safe `SfAddDeclStepProviderPrefixExt` for every `.inductDecl` in `bs_kissat_decls`
(indices `0..6`: `False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`, `NativeBinWp`). -/
structure SfKissat10IndBridgePackExt
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  ind_prov : ∀ idx lpsI np tys isU, idx < bs_kissat_decls.length →
    bs_kissat_decls[idx]? = some (.inductDecl lpsI np tys isU) →
    SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU)

/-- **Standard-Core Kissat-10 `.inductDecl` Bridge Pack (`SfKissat10IndBridgePackStd`)**:
supplies `SfAddDeclStepProviderPrefixStd` for every `.inductDecl` in `bs_kissat_decls`, plugging
straight into `UnivLoopCastB7Base.SfLoopStepSoundPrefixGuided` and `#96`! -/
structure SfKissat10IndBridgePackStd
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  ind_prov : ∀ idx lpsI np tys isU, idx < bs_kissat_decls.length →
    bs_kissat_decls[idx]? = some (.inductDecl lpsI np tys isU) →
    SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU)

/-- Constructs `SfKissat10IndBridgePackExt` directly from `#86`'s `SfIndPhase1CompiledBridge7` +
`SfIndLoop7StepOracle7` via `sfAddDeclStepProviderPrefixExt_of_induct_compiled7`! -/
theorem sfKissat10IndBridgePackExt_of_compiled7
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (hInd7 : ∀ idx lpsI np tys isU, idx < bs_kissat_decls.length →
      bs_kissat_decls[idx]? = some (.inductDecl lpsI np tys isU) →
      ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64), SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
        ∃ addrs : LkTcCallbackAddrs,
          addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
          addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
          ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
            (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
            (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
            SfLoop7State GEnvInv budSub bud oc lkenv env Msem →
            let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
              ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
            (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
              TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
            (∀ {m0 : Mem 64} {Q0 : Post [i32]},
              Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
                (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
                (fun _ _ _ _ => False) ↔
              lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
                (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                  (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
                (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
                (fun _ _ _ _ => False)) ∧
            (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
              SfIndOpsRoMatch ro pW pI pC pS pT pD →
              SfIndPhase1CompiledBridge7 budSub Γext Ψ ro Γalg
                (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                  (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                    ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                  (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                    SfScratchOwned (sfScratchOwn rt)
                      ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
                  env lkenv lpsI)
                env lkenv rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
            SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lpsI np tys) :
    SfKissat10IndBridgePackExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem :=
  ⟨fun idx lpsI np tys isU hLt hAt =>
    sfAddDeclStepProviderPrefixExt_of_induct_compiled7 hΨm hcs
      (sem.prefix_to_meta7 hLt) (sem.meta7_to_next hLt) (hInd7 idx lpsI np tys isU hLt hAt)⟩

/-- Constructs `SfKissat10IndBridgePackExt` directly from `#71` `AddIndCoreEntry7`
(`SfIndCoreWiringExt`) via `sfAddDeclStepProviderPrefixExt_of_induct_addIndCore`! -/
theorem sfKissat10IndBridgePackExt_of_addIndCore
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (hIndCore : ∀ idx lpsI np tys isU, idx < bs_kissat_decls.length →
      bs_kissat_decls[idx]? = some (.inductDecl lpsI np tys isU) →
      SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU) :
    SfKissat10IndBridgePackExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem :=
  ⟨fun idx lpsI np tys isU hLt hAt =>
    sfAddDeclStepProviderPrefixExt_of_induct_addIndCore hΨm hcs
      (sem.prefix_to_meta7 hLt) (sem.meta7_to_next hLt) (hIndCore idx lpsI np tys isU hLt hAt)⟩

/-- Lifts any freeing-safe `SfKissat10IndBridgePackExt` into `SfKissat10IndBridgePackStd` whenever
the live heap carries separated `del_stack` ownership. -/
theorem sfKissat10IndBridgePackStd_of_ext
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hExt : SfKissat10IndBridgePackExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem)
    (hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
      (LkLiveHeapInvCore rt H0 ⋆ P) m3 → ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3) :
    SfKissat10IndBridgePackStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem :=
  ⟨fun idx lpsI np tys isU hLt hAt =>
    sfAddDeclStepProviderPrefixStd_of_ext (hExt.ind_prov idx lpsI np tys isU hLt hAt) hDelSep⟩

/-! ## 2. Compiled Mode-V `WithNb` (`#67+#82+#89+#90+#93`) Non-Inductive Step Bridge -/

/-- **Compiled Mode-V `WithNb` Closed Certificate (`#67 + #82 + #89 + #90`):**
jointly certifies `SfStrictModeVAllClosedBundle ro cfg Ψall` (live `hooks ≠ 0`,
`lk_tc_accel_dispatch` + `lk_sf_tc_unfold_definition`), `732`-fn
`sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on BOTH `sf3bAdCodeWithNb` and
`sfModeVAdCodeWithNb`, `TcSoundOpsBCast InBound8`, AND unconditional `bvSolveVerifiedBin`
`ModuleOk`! -/
theorem sfModeV_withNb_allClosed_and_tcOps_of_prefix
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    {rt pool st envPtr opsRaw : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (W : SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      rt pool envPtr StInitMem)
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    {idx : Nat} {decl : LkDecl} (hLt : idx < bs_kissat_decls.length)
    (hAt : bs_kissat_decls[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    (S7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV)
    (hMeta : SfUnifiedCicMeta InBound8 bud env oc lkenv)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsRaw
      (sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw)
      H0 Roots ExtFrame KeepMeta lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    SfStrictModeVAllClosedBundle ro cfg Ψall ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    TcSoundOpsBCast InBound8 bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame KeepMeta env lkenv
        (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs (Ψ ro) lkenv envPtr ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  obtain ⟨Ψmv, hLeMv, hAccel⟩ := W.modeVAccel idx decl cfg hLt hAt hNotInd hMeta
  have hMvBv := sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb deps ro W.hCoreVm cfg hMeta hLeMv
    hAccel
  have h4b := sf3bAdCode_has_all4_ad_of_master deps true ro Ψtc W.hL2 W.hL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  have hLeAll := sf3bAdCode_le_sfModeVAdCodeWithNb deps [bvSolveVerifiedBin] ro
  exact ⟨hMvBv.1,
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc W.hL2 W.hL2Asm,
    sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc W.hL2 W.hL2Asm
      (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
      (indCtxRaw := indCtxRaw) hAd,
    ⟨fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.2 xs m Q X h)⟩,
    sfTcSnap_tcSoundOpsBCast_of_state7 S7 hCb,
    hMvBv.2⟩

/-- **`#93 UnivKissat10TailGEnv` + `#82` + `#89` + `#96` Bridge
(`sfKissat10_tail5_crMetaB_bridge`):**
lifts ANY Prefix 1–5 `KissatPrefix5GEnvModel` into full `10/10` `GEnvModel`, `CrMetaBaseWfB`,
`StrengthenLcUninhWfB`, `SfCtxWfTcMetaBundleB` (`0` `hStr2` residual!), AND `#96` `envKissat10`
consistency + `kissat_unsat_ok` + `evalNativeBinRc = 20` + `bvSolveVerifiedBin` `ModuleOk`! -/
theorem sfKissat10_tail5_crMetaB_bridge
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i)
    (hP5 : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ U, ∃ M5, KissatPrefix5GEnvModel U v0 M5)
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (S10 : SfMetaIndState7 UnivMetaStructEtaWitnessHelpers.budKissat10
      UnivMetaStructEtaWitnessHelpers.budKissat10 UnivMetaStructEtaWitnessHelpers.envKissat10
      (fun _ _ _ _ _ _ => False) lkenvKissat10 Msem)
    (hnm : NoMultiFieldStruct lkenvKissat10) (hNZI : NoZeroIndexOneCtor lkenvKissat10)
    (hnoEta : ∀ nm iv, lkenvKissat10.find? nm = some (.inductInfo iv) → iv.hasEta = false) :
    let budT := UnivMetaStructEtaWitnessHelpers.budKissat10
    let envT := UnivMetaStructEtaWitnessHelpers.envKissat10
    (∀ U, ∃ M, GEnvModel boundedHierarchy8 budT envT U v M) ∧
    DefEqsSynInvB InBound8 budT envT ∧
    CrMetaBaseWfB InBound8 budT envT v ∧
    StrengthenLcUninhWfB InBound8 budT envT lkenvKissat10 v ∧
    UnivTcCtxWfMetaBBase.SfCtxWfTcMetaBundleB InBound8 budT envT lkenvKissat10 v ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  let budT := UnivMetaStructEtaWitnessHelpers.budKissat10
  let envT := UnivMetaStructEtaWitnessHelpers.envKissat10
  have hTail : ∀ v0, (∀ i, 1 ≤ v0 i) →
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 budT envT U v0 M) ∧
      DefEqsSynInvB InBound8 budT envT ∧ CrMetaBaseWfB InBound8 budT envT v0 ∧
      StrengthenLcUninhWfB InBound8 budT envT lkenvKissat10 v0 := fun v0 hv0 => by
    have hT := kissat10_crMetaBaseWfB_of_prefix5_gEnvModel
      (fun U v1 hv1 => hP5 v1 hv1 U) hv0
    exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩
  have hTv := hTail v hvPos
  have hCtx := sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB S10 hvPos hTv.1 hTv.2.1
    hnm hNZI hnoEta (fun v0 hv0 => (hTail v0 hv0).2.2.1)
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  exact ⟨hTv.1, hTv.2.1, hTv.2.2.1, hTv.2.2.2, hCtx, hK.2.1,
    hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
    hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Standard-Core Compiled Mode-V `WithNb` Non-Inductive Provider
(`sfAddDeclStepProviderPrefixStd_nonInd_modeV_withNb`):**
discharges `SfAddDeclStepProviderPrefixStd` across ALL non-inductive indices of `bs_kissat_decls`
(decls 8, 9, 10: `evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`) directly from `#82` + `SF-3a` +
`addDeclStep_castB_sound` + `SfKissat10PrefixSemPack`! -/
theorem sfAddDeclStepProviderPrefixStd_nonInd_modeV_withNb
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (W : SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      rt pool envPtr StInitMem)
    {idx : Nat} {decl : LkDecl} (hLt : idx < bs_kissat_decls.length)
    (hAt : bs_kissat_decls[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx decl := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame _ hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hCbAll⟩ :=
    W.cbBridge idx decl pChk pES pIP pDE pAI ctxRaw hLt hAt hNotInd hRo
  obtain ⟨⟨Msem, hS7⟩, _⟩ := sem.prefix_to_meta7 hLt hInv.2.2.2.2.2.2
  obtain ⟨budSubC, budC, hSubLEC, hBudLEC, _, hTrC, hUsesC, hmC⟩ :=
    sfTcSnap_cumCastB8_of_wfStd3CastB7 hInv.1 hInv.2.1
  obtain ⟨okValC, hLvlBC, hCbC⟩ :=
    hCbAll budC oc lkenv env H0 st opsRaw Roots ExtFrame kept hmC hInv.2.2.1
  obtain ⟨okVal7, hLvlB7, hCb7⟩ :=
    hCbAll bud oc lkenv env H0 st opsRaw Roots ExtFrame kept
      (sfMetaIndState7_to_castMeta hS7) hInv.2.2.1
  let denWf := sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)
  have hTcC : TcSoundOpsBCast InBound8 budC env oc okValC denWf addrs (Ψ ro) lkenv envPtr :=
    sfMaster_tcSoundOpsBCast_of_compiled hUsesC hmC hCbC
  have hTc7 : TcSoundOpsBCast InBound8 bud env oc okVal7 denWf addrs (Ψ ro) lkenv envPtr :=
    sfTcSnap_tcSoundOpsBCast_of_state7 hS7 hCb7
  obtain ⟨hOpsAl, ⟨Fwf, hSepWf⟩, hPin3⟩ :=
    W.envWf3aStd idx decl lkenv H0 st hooks ctxRaw opsRaw pChk pES pIP pDE pAI RoFrame F0 m3
      hLt hAt hNotInd (by dsimp only [lkConcreteHeapDen] at hm3; exact hm3)
  have hEnv3 :=
    sfTcSnap_mkNonIndEnvWf (Roots := Roots) h0 h1 h2 h3 h4 h5 hOwn3 hSepWf hPin3
  have hPayC := sfTcSnap_mkNonIndPayCastB (budSubC := budSubC) (Γext := Γext) (Ψ := Ψ) (ro := ro)
    (pool := pool) (env := env) W.ext3a (W.kmF ExtFrame kept) hOpsAl hDecl hRoot hNotInd hEnv3
  refine ⟨denWf, addrs, h0, h1, h2, h3, h4, h5, hEnv3, ?_, ⟨okVal7, hLvlB7, hTc7⟩, ?_⟩
  · intro lkenv' m' hDen'
    obtain ⟨H', _, F2', hLe', hOwn', hCore'⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
    exact ⟨H', F2', hLe', hOwn', hCore'.2.2.2⟩
  · intro Q hPre
    have hWp := addDeclStep_castB_sound hΨm hcs hTrC hInv.2.2.1 hPol.1
      ⟨⟨okValC, hLvlBC, hTcC⟩, hPayC⟩ hEnv3 hPre
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWp
    rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
    refine ⟨hq, fun hrc => ?_⟩
    obtain ⟨budSubC', budC', lkenv', env', oc', hDen', hOutC⟩ := hok hrc
    obtain ⟨budSub7', bud7', hOutP⟩ :=
      sem.nonInd_pres hLt hAt hNotInd hSubLEC hBudLEC hInv.1 hInv.2.1 hInv.2.2.2.2.2.2 hOutC
    exact ⟨budSub7', bud7', lkenv', env', oc', hDen', hOutP⟩

/-- **Freeing-Safe Compiled Mode-V `WithNb` Non-Inductive Provider
(`sfAddDeclStepProviderPrefixExt_nonInd_modeV_withNb`):**
exact `LkLiveHeapExtCore rt` sibling preserving `rm.delStack` ownership via
`sfOpsDenEnvFramedWf_to_liveEnvCoreExt`! -/
theorem sfAddDeclStepProviderPrefixExt_nonInd_modeV_withNb
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (W : SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      rt pool envPtr StInitMem)
    {idx : Nat} {decl : LkDecl} (hLt : idx < bs_kissat_decls.length)
    (hAt : bs_kissat_decls[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx decl := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame _ hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hCbAll⟩ :=
    W.cbBridge idx decl pChk pES pIP pDE pAI ctxRaw hLt hAt hNotInd hRo
  obtain ⟨⟨Msem, hS7⟩, _⟩ := sem.prefix_to_meta7 hLt hInv.2.2.2.2.2.2
  obtain ⟨budSubC, budC, hSubLEC, hBudLEC, _, hTrC, hUsesC, hmC⟩ :=
    sfTcSnap_cumCastB8_of_wfStd3CastB7 hInv.1 hInv.2.1
  obtain ⟨okValC, hLvlBC, hCbC⟩ :=
    hCbAll budC oc lkenv env H0 st opsRaw Roots ExtFrame kept hmC hInv.2.2.1
  obtain ⟨okVal7, hLvlB7, hCb7⟩ :=
    hCbAll bud oc lkenv env H0 st opsRaw Roots ExtFrame kept
      (sfMetaIndState7_to_castMeta hS7) hInv.2.2.1
  let denWf := sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)
  have hTcC : TcSoundOpsBCast InBound8 budC env oc okValC denWf addrs (Ψ ro) lkenv envPtr :=
    sfMaster_tcSoundOpsBCast_of_compiled hUsesC hmC hCbC
  have hTc7 : TcSoundOpsBCast InBound8 bud env oc okVal7 denWf addrs (Ψ ro) lkenv envPtr :=
    sfTcSnap_tcSoundOpsBCast_of_state7 hS7 hCb7
  obtain ⟨Fds, hmStd⟩ := lkLiveHeapExtCore_to_core
    (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0)
    (by dsimp only [lkConcreteHeapDenExt] at hm3; fperm hm3)
  obtain ⟨hOpsAl, ⟨Fwf, hSepWf⟩, hPin3⟩ :=
    W.envWf3aStd idx decl lkenv H0 st hooks ctxRaw opsRaw pChk pES pIP pDE pAI RoFrame (F0 ⋆ Fds)
      m3 hLt hAt hNotInd (by fperm hmStd)
  have hEnv3 :=
    sfTcSnap_mkNonIndEnvWf (Roots := Roots) h0 h1 h2 h3 h4 h5 hOwn3 hSepWf hPin3
  have hPayC := sfTcSnap_mkNonIndPayCastB (budSubC := budSubC) (Γext := Γext) (Ψ := Ψ) (ro := ro)
    (pool := pool) (env := env) W.ext3a (W.kmF ExtFrame kept) hOpsAl hDecl hRoot hNotInd hEnv3
  refine ⟨denWf, addrs, h0, h1, h2, h3, h4, h5, hEnv3,
    fun lkenv' m' hDen' => sfOpsDenEnvFramedWf_to_liveEnvCoreExt hDen',
    ⟨okVal7, hLvlB7, hTc7⟩, ?_⟩
  intro Q hPre
  have hWp := addDeclStep_castB_sound hΨm hcs hTrC hInv.2.2.1 hPol.1
    ⟨⟨okValC, hLvlBC, hTcC⟩, hPayC⟩ hEnv3 hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSubC', budC', lkenv', env', oc', hDen', hOutC⟩ := hok hrc
  obtain ⟨budSub7', bud7', hOutP⟩ :=
    sem.nonInd_pres hLt hAt hNotInd hSubLEC hBudLEC hInv.1 hInv.2.1 hInv.2.2.2.2.2.2 hOutC
  exact ⟨budSub7', bud7', lkenv', env', oc', hDen', hOutP⟩

/-! ## 3. Kissat-10 Prefix-Guided Loop Steps & `#96` Arena Convergence Capstone -/

/-- **Freeing-Safe Kissat-10 Prefix-Guided Loop Step
(`sfLoopStepSoundPrefixGuidedExt_kissat10_of_prefixAndInd`):**
combines compiled Mode-V `WithNb` non-inductive steps (`decls 8..10`) with `.inductDecl`
(`decls 1..7` via `SfIndPhase1CompiledBridge7` or `AddIndCoreEntry7`) into
`SfLoopStepSoundPrefixGuidedExt`! -/
theorem sfLoopStepSoundPrefixGuidedExt_kissat10_of_prefixAndInd
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {slabPtr hooks envRaw stRaw declsPtr : BitVec 64}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (W : SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      slabPtr 0#64 envRaw sfTcStateInitMem)
    (hInd : SfKissat10IndBridgePackExt PrefixInv Γext Ψ ro slabPtr 0#64 envRaw sfTcStateInitMem) :
    SfLoopStepSoundPrefixGuidedExt LkAxiomIsCanonStd3 bs_kissat_decls PrefixInv sfTcStateInitMem
      (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundPrefixGuidedExt_of_checkDeclHooks_ext
    (fun h => sfTcStateInitMem_header h)
    (fun bp hbp => by simp only [List.mem_singleton] at hbp; exact Or.inl (by rw [hbp]))
    (fun idx lpsI np tys isU hLt hAt => hInd.ind_prov idx lpsI np tys isU hLt hAt)
    (fun idx d hLt hAt _ hNotInd =>
      sfAddDeclStepProviderPrefixExt_nonInd_modeV_withNb hΨm hcs sem W hLt hAt hNotInd)

/-- **Standard-Core Kissat-10 Prefix-Guided Loop Step
(`sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd`):**
exact `UnivLoopCastB7Base.SfLoopStepSoundPrefixGuided` matching `#96`'s
`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`! -/
theorem sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {slabPtr hooks envRaw stRaw declsPtr : BitVec 64}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (W : SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      slabPtr 0#64 envRaw sfTcStateInitMem)
    (hInd : SfKissat10IndBridgePackStd PrefixInv Γext Ψ ro slabPtr 0#64 envRaw sfTcStateInitMem) :
    SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 bs_kissat_decls PrefixInv sfTcStateInitMem
      (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundPrefixGuided_of_checkDeclHooks_ext
    (fun h => sfTcStateInitMem_header h)
    (fun bp hbp => by simp only [List.mem_singleton] at hbp; exact Or.inl (by rw [hbp]))
    (fun idx lpsI np tys isU hLt hAt => hInd.ind_prov idx lpsI np tys isU hLt hAt)
    (fun idx d hLt hAt _ hNotInd =>
      sfAddDeclStepProviderPrefixStd_nonInd_modeV_withNb hΨm hcs sem W hLt hAt hNotInd)

/-- **Headline Kissat-10 Mode-V `WithNb` Prefix-Guided Arena Convergence Theorem
(`sfTcSnapKissat10_modeV_withNb_prefixGuided_of_prefixAndInd`):**
consumes ONLY the prefix-indexed semantic pack `SfKissat10PrefixSemPack` (`PrefixInv 0..10` +
`CrMetaBaseWfB` + `GEnvModel` + `WFStd3CastB7` + `TrEnvCastB7` + `EnvFreshAligned` + decl-10
`bvSolveVerifiedBin = 20`), the compiled Mode-V `WithNb` non-inductive wiring
`SfKissat10ModeVNonIndWiring`, and the compiled `.inductDecl` bridge `SfKissat10IndBridgePackStd`,
and yields the full **`Func.wpRoInd` `sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`**
conclusion on `lk_sf_check_arena_native.body` for `#[bs_kissat, mv_kissat]` alongside `#90`
`732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on `sf3bAdCodeWithNb` &
`sfModeVAdCodeWithNb`, unconditional `bvSolveVerifiedBin` `ModuleOk`, AND `#96` `envKissat10`
consistency + `kissat_unsat_ok`! -/
theorem sfTcSnapKissat10_modeV_withNb_prefixGuided_of_prefixAndInd
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro)))
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (lkAddDeclFullEntrySpec Γext Ψ ro))
        (fun _ => True) EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv
        (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (lkAddDeclFullBodySpec Γext Ψ ro))
        (fun _ => True) EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv
        (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfKissatMvDeclSafe
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (lkAddDeclFullEntrySpec Γext Ψ ro))
        EnvInv TcInv MvTcInv (scrBufs[0]!).1 pCb pExec)
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      SfKissatMvDeclSafe
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (lkAddDeclFullBodySpec Γext Ψ ro))
        EnvInv TcInv MvTcInv (scrBufs[0]!).1 pCb pExec)
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    (sem : SfKissat10PrefixSemPack PrefixInv GEnvInv)
    (W : ∀ slabPtr envRaw : BitVec 64,
      SfKissat10ModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
        slabPtr 0#64 envRaw sfTcStateInitMem)
    (hInd : ∀ slabPtr envRaw : BitVec 64,
      SfKissat10IndBridgePackStd PrefixInv Γext Ψ ro slabPtr 0#64 envRaw sfTcStateInitMem) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length)))
      (fun _ _ _ _ => False) ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γ body xs m Q X)) := by
  have hInM : SpecMono (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro)) :=
    lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (lkAddDeclFullEntrySpec_mono Γext Ψ ro)
  have hOutM : SpecMono (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro)) :=
    lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (lkAddDeclFullBodySpec_mono Γext Ψ ro)
  have hWp := sfTcSnapKissat10_modeV_withNb_prefixGuided_closed deps api hL2Sub ro hL1Le hndRt hfl
    hsc hInM hOutM hDeclOut hin hscr hnwi hCb hEx hm hEnvInit hTcInit hMvTcInit hMvTcLoc
    hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut sem.prefix0
    (fun slabPtr hooks envRaw stRaw declsPtr =>
      sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd hΨm hcs sem
        (W slabPtr envRaw) (hInd slabPtr envRaw))
  have hW0 := W 0#64 0#64
  have h4b := sf3bAdCode_has_all4_ad_of_master deps true ro Ψtc hW0.hL2 hW0.hL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  have hLeAll := sf3bAdCode_le_sfModeVAdCodeWithNb deps [bvSolveVerifiedBin] ro
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  exact ⟨hWp,
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc hW0.hL2 hW0.hL2Asm,
    sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc hW0.hL2 hW0.hL2Asm
      (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
      (indCtxRaw := indCtxRaw) hAd,
    ⟨fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.2 xs m Q X h)⟩,
    ⟨hK.1, hK.2.1, sem.decl10_modeV_eval.1, sem.decl10_modeV_eval.2,
     hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkAddDeclFullEntrySpec_mono
#assert_std3 SfKissat10PrefixSemPack
#assert_std3 SfKissat10ModeVNonIndWiring
#assert_std3 SfKissat10IndBridgePackExt
#assert_std3 SfKissat10IndBridgePackStd
#assert_std3 sfKissat10IndBridgePackExt_of_compiled7
#assert_std3 sfKissat10IndBridgePackExt_of_addIndCore
#assert_std3 sfKissat10IndBridgePackStd_of_ext
#assert_std3 sfModeV_withNb_allClosed_and_tcOps_of_prefix
#assert_std3 sfKissat10_tail5_crMetaB_bridge
#assert_std3 sfAddDeclStepProviderPrefixStd_nonInd_modeV_withNb
#assert_std3 sfAddDeclStepProviderPrefixExt_nonInd_modeV_withNb
#assert_std3 sfLoopStepSoundPrefixGuidedExt_kissat10_of_prefixAndInd
#assert_std3 sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd
#assert_std3 sfTcSnapKissat10_modeV_withNb_prefixGuided_of_prefixAndInd

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
